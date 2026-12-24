import MoulinUnaided.Proof.Joined.ManyGame
import MoulinUnaided.Proof.Joined.Steps
/-! # The game with draws ahead runs in lockstep with the joined game -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}

theorem ret_left {α β : Type} {r : α → β → Prop} {a} {p : Prog Oracle Oracle.Answer β} (h : Lock r (.ret a) p) : ∃ b, p = .ret b ∧ r a b := by
  cases h with | ret h => exact ⟨_, rfl, h⟩
/-- The shared state as one of the scheme with one key, where each draw ahead is read at a key of our choice. -/
def view (σ : ℕ → Pair) (z : Sh) : Shared :=
  (({ z.1.1 with drawn := fun j => (z.1.1.drawn j).or ((z.1.2.2 j).map (· (σ j))) }, 0), z.2)
abbrev ours (Q : Caps) : Left := ⟨Q, Sh, link, fun X z z' => ∀ σ, SRel X (view σ z) z'⟩
theorem lift {α β : Type} {X : Frame} {i} {P : α → β → Prop} {p : Party α} {p' : Party β} (h : Both (own Q) X i P p p')
    (e : ∀ z : Sh, (∀ σ, ∃ z', SRel X (view σ z) z') → ∃ a z₁, p.serve (link (· ∈ X.C) i) z = .ret (a, z₁) ∧
      ∀ σ, ∃ σ', run Q (· ∈ X.C) i p (view σ' z) = .ret (a, view σ z₁)) : Both (ours Q) X i P p p' := fun z z' s => by
  obtain ⟨a, z₁, e1, e2⟩ := e z fun σ => ⟨z', s σ⟩
  have at' (σ) : ∃ b, run Q (· ∈ X.C) i p' z' = .ret b ∧ P a b.1 ∧ SRel X (view σ z₁) b.2 := by
    obtain ⟨σ', e⟩ := e2 σ
    have : Lock _ (run Q (· ∈ X.C) i p (view σ' z)) _ := h _ z' (s σ')
    rw [e] at this
    exact ret_left this
  obtain ⟨b, hb, h1, -⟩ := at' 0
  show Lock _ (p.serve (link _ i) z) (run Q _ i p' z')
  rw [e1, hb]
  exact .ret ⟨h1, fun σ => let ⟨_, hb', h⟩ := at' σ; Prog.ret.inj (hb.symm.trans hb') ▸ h.2⟩
theorem acts {X : Frame} {i} (hi : i ∉ X.C) (x) (z : Sh) : ∃ a z₁, (act x).serve (link (· ∈ X.C) i) z = .ret (a, z₁) ∧
    ∀ σ, ∃ σ', run Q (· ∈ X.C) i (act x) (view σ' z) = .ret (a, view σ z₁) := ⟨_, _, rfl, fun σ => ⟨σ, run_act hi ..⟩⟩
instance : Laws (ours Q) where
  oracle _ _ _ _ := rfl
  send hi _ _ _ e q := lift (Own.send hi e q) fun z _ => acts hi _ z
  other hi _ h := lift (Own.other hi h) fun z _ => acts hi _ z
  fetch {X i} hi m m' h sid t new := lift (Own.fetch hi h sid t new) fun z s => by
    obtain ⟨⟨b, k, T⟩, d⟩ := z
    have e (z : Shared) : run Q (· ∈ X.C) i (m.fetch sid t new) z =
        (fun r => (r.1.map fun f => { m with got := update m.got sid (update (m.got sid) new f) }, r.2, z.2)) <$>
          (protocol Q).ideal (· ∈ X.C) (some i) (.fetch sid t new) z.1 := by
      show Prog.bind (Prog.bind (_ <$> _) _) _ = _
      simp only [Prog.map_eq, Prog.bind_assoc]; rfl
    have e' : (m.fetch sid t new).serve (link (· ∈ X.C) i) ((b, k, T), d) =
        (fun r => (r.1.map fun f => { m with got := update m.got sid (update (m.got sid) new f) }, r.2, d)) <$>
          fetchE (· ∈ X.C) i sid t new (b, k, T) := by
      show Prog.bind (_ <$> _) _ = _
      simp only [Prog.map_eq, Prog.bind_assoc]; rfl
    have may (σ) : (view σ ((b, k, T), d)).1.1.may (· ∈ X.C) i sid t new = b.may (· ∈ X.C) i sid t new := rfl
    simp only [e, e', fetchE, Prep.answer, may]
    cases hm : b.may (· ∈ X.C) i sid t new with
    | none => exact ⟨_, _, rfl, fun σ => ⟨σ, rfl⟩⟩
    | some N =>
      cases hd : b.drawn sid with
      | some f =>
        refine ⟨_, _, rfl, fun σ => ⟨σ, ?_⟩⟩
        simp only [view, hd, Option.elim_some, Option.some_or]
        refine congrArg (fun x => Prog.ret (_, (Prep.mk _ _ x _, _), _)) (funext fun j => ?_)
        by_cases c : j = sid <;> simp [Prep.give, c]
      | none =>
        cases hT : T sid with
        | none =>
          obtain ⟨z', s⟩ := s 0
          obtain ⟨f, c, -⟩ := s.drawn sid t ((s.named sid).symm.trans (congrArg _ (may_named hm)))
          simp [view, hd, hT] at c
        | some F =>
          refine ⟨_, _, rfl, fun σ => ⟨update σ sid (keyAt k sid t), ?_⟩⟩
          simp only [view, hd, hT, Option.elim_some, Option.none_or, Option.map_some, update_self]
          refine congrArg (fun x => Prog.ret (_, (Prep.mk _ _ x _, _), _)) (funext fun j => ?_)
          by_cases c : j = sid <;> simp [Prep.give, c]
/-- The state as one of the scheme with one key. -/
def St.cfg (σ : ℕ → Pair) (u : St Q) : Cfg Q := ⟨u.1, u.2.1, view σ u.2.2⟩
def Tied (C : Finset ℕ) (live : Lives) (u : St Q) (g' : Cfg Q) : Prop := ∀ σ, Rel C live (u.cfg σ) g'
variable {live : Lives} {u : St Q} {g' : Cfg Q}
theorem Tied.step (r : Tied C live u g') (x : Move (scheme Q)) (ho : Open Q live x) : Lock (fun a b => b.1 = patch Q live x a.1 ∧
    Tied C live a.2 b.2 ∧ (Cfg.prep b.2).named = g'.prep.named ∧ (Cfg.prep b.2).count = g'.prep.count)
    (host Q C x u) ((model Q).answer x g') := by
  have bad : u.1.Corrupt = (· ∈ C) := (r 0).bad
  have plain (a) (u₁ : St Q) (e : host Q C x u = .ret (a, u₁)) (e' : ∀ σ, (model Q).answer x (u.cfg σ) = .ret (a, u₁.cfg σ)) :
      Lock (fun a b => b.1 = patch Q live x a.1 ∧ Tied C live a.2 b.2 ∧ (Cfg.prep b.2).named = g'.prep.named ∧
        (Cfg.prep b.2).count = g'.prep.count) (host Q C x u) ((model Q).answer x g') := by
    have at' (σ) := ret_left (e' σ ▸ (r σ).step x ho)
    obtain ⟨b, hb, h1, -, h2⟩ := at' 0
    rw [e, hb]
    exact .ret ⟨h1, fun σ => let ⟨_, hb', h⟩ := at' σ; Prog.ret.inj (hb.symm.trans hb') ▸ h.2.1, h2⟩
  rcases x with z | ⟨j, n, x⟩ | j | ⟨c, (_ | ⟨sid, t, new⟩) | y | y⟩
  · exact .ask z fun _ => .ret ⟨rfl, r, rfl, rfl⟩
  · by_cases c : ¬ u.1.Corrupt j ∧ (model Q).allows u.1 j n x ∧ (x.isLeft → ∀ t, ¬ u.1.Started j n t)
    swap
    · exact plain none u (if_neg c) fun σ => if_neg c
    have hj : j ∉ C := fun e => c.1 (bad ▸ e)
    have hl : g'.log = u.1 := (r 0).log
    rw [host, if_pos c, step_eq, hl, if_pos c, bad]
    refine .draw _ fun _ => Lock.map (step_step (Y := ours Q) (X := ⟨C, live, g'.prep.named, g'.prep.count⟩) hj ((r 0).machines j hj) x
      (by rintro _ _ _ _ _ rfl; exact ho) _ _ fun σ => (r σ).shared) ?_
    rintro ⟨⟨y, s₁⟩, z⟩ ⟨⟨y', s₁'⟩, z'⟩ ⟨⟨rfl, hm⟩, hs⟩
    have e1 : z'.1.1.named = g'.prep.named := (hs 0).named'
    have e2 : z'.1.1.count = g'.prep.count := (hs 0).count'
    refine ⟨rfl, fun σ => ⟨rfl, fun k => ?_, by simp only [Cfg.prep, e1, e2]; exact hs σ, fun k hk => ?_,
      by simpa only [Cfg.prep, e1] using (r σ).dead⟩, e1, e2⟩
    · rw [← (r σ).corrupt]; simp [St.cfg, Log.Corrupt, Log.add]
    · simp only [Cfg.prep, e1, e2, St.cfg]
      by_cases ek : k = j
      · subst ek; rw [@update_self _ _ (_), @update_self _ _ (_)]; exact hm
      · rw [@update_of_ne _ _ (_) _ _ ek, @update_of_ne _ _ (_) _ _ ek]; exact (r σ).machines k hk
  · exact plain none u rfl fun σ => by rw [Model.answer, if_neg fun c => c.1]; rfl
  · exact ho.elim
  · by_cases h : ∀ i ∈ c, u.1.Corrupt i
    · refine plain (some none) u (congrArg (fun a => Prog.ret (a, u)) (if_pos h)) fun σ => (if_pos h).trans ?_
      rcases c with _ | c
      · rfl
      · simp only [St.cfg, Prep.answer, Prep.may, h c rfl, not_true, false_and, and_false, if_false, Option.bind_fun_none]; rfl
    · exact plain none u (congrArg (fun a => Prog.ret (a, u)) (if_neg h)) fun σ => if_neg h
  · by_cases h : ∀ i ∈ c, u.1.Corrupt i
    · refine plain (some (Act.idle (τ := τ) y)) u (congrArg (fun a => Prog.ret (a, u)) (if_pos h)) fun σ => (if_pos h).trans ?_
      rcases c with _ | c
      · rfl
      · simp only [St.cfg]; erw [if_pos (h c rfl)]; rfl
    · exact plain none u (congrArg (fun a => Prog.ret (a, u)) (if_neg h)) fun σ => if_neg h
  · by_cases h : ∀ i ∈ c, u.1.Corrupt i
    · refine plain _ (u.1, u.2.1, u.2.2.1, (u.2.2.2.look (· ∈ C) y).2) (congrArg Prog.ret (if_pos h)) fun σ => (if_pos h).trans ?_
      simp only [St.cfg, bad]; rfl
    · exact plain none u (congrArg Prog.ret (if_neg h)) fun σ => if_neg h
theorem Rel.recount {g g' h h' : Cfg Q} (r : Rel C live g g') (n) (e : h = { g with shared := (({ g.prep with count := n }, 0), g.shared.2) })
    (e' : h' = { g' with shared := (({ g'.prep with count := n }, 0), g'.shared.2) }) : Rel C live h h' := by
  subst e e'
  have s := r.shared
  exact ⟨r.log, r.corrupt, ⟨rfl, rfl, s.named, rfl, s.fetched, s.drawn, s.board, s.quiet⟩,
    fun i hi => let m := r.machines i hi; ⟨m.eq, m.fresh, m.stored, fun k y e => by have := m.runs k y e; cases y <;> exact this⟩, r.dead⟩
theorem Tied.enter (r : Tied C live u g') {sid t} (N L F) (h : Takes G Q C g'.prep sid t) (hd : u.2.2.1.1.drawn sid = none)
    {f'} (hF : ∀ s, kept C t L (F s) = f') : Tied C (update live sid L) (u.on (setAhead (named G Q C sid t N u.2.2.1) sid F))
      { g' with shared := (({ name G Q C g'.prep sid t with drawn := update g'.prep.drawn sid (some f') }, 0), g'.shared.2) } := fun σ => by
  have s := (r σ).shared
  have cnt : u.2.2.1.1.count = g'.prep.count := s.count
  have ok := h.2
  unfold name Prep.nameUpTo at ok
  dsimp only at ok
  split_ifs at ok with c
  swap
  · rw [h.1] at ok; cases ok
  have hb : u.2.2.1.1.named sid = none := Option.map_eq_none_iff.1 ((s.named sid).trans (congrArg (Option.map _) h.1))
  have r₀ := Rel.recount (r σ) (0, g'.prep.count.2) rfl rfl
  have le : ((0, g'.prep.count.2) : ℕ × ℕ × ℕ) + (match t with | .keygen _ => (1, 0, 0) | .reshare .. => (0, 1, 0) | .batch .. => (0, 0, 1)) ≤
      (1, Q.resharings, Q.batches) := ⟨by cases t <;> simp, by have := c.2.2.2; cases t <;> exact this⟩
  have tk : Joined.Takes Q C { g'.prep with count := (0, g'.prep.count.2) } sid t :=
    ⟨h.1, by unfold Prep.name; dsimp only; rw [if_pos ⟨h.1, c.2.1, by cases t <;> exact le⟩]; simp⟩
  obtain ⟨n, e2⟩ : ∃ n, ∀ (b : Prep) N, b.named sid = none → b.count = g'.prep.count →
      b.nameUpTo G Q (· ∈ C) sid t N = { b with named := update b.named sid (t, N), count := n } :=
    ⟨_, fun b N h1 h2 => by unfold Prep.nameUpTo; dsimp only; rw [h2, if_pos ⟨h1, c.2⟩]⟩
  obtain ⟨n₀, e3⟩ : ∃ n, ∀ (b : Prep) N, b.named sid = none → Prep.name { b with count := (0, g'.prep.count.2) } Q (· ∈ C) sid t N =
      { b with named := update b.named sid (t, N), count := n } :=
    ⟨_, fun b N h1 => by unfold Prep.name; dsimp only; rw [if_pos ⟨h1, c.2.1, by cases t <;> exact le⟩]⟩
  refine Rel.recount (r₀.enter sid t N L (F (σ sid)) tk) n ?_ ?_
  · have := e3 (view σ u.2.2).1.1 N hb
    simp only [St.cfg, St.on, setAhead, named, Cfg.enter, Cfg.prep, Cfg.key, e2 _ N hb cnt] at this ⊢
    rw [this]
    refine congrArg (fun x => (⟨u.1, u.2.1, ((Prep.mk _ n x _, 0), u.2.2.2)⟩ : Cfg Q)) (funext fun j => ?_)
    by_cases e : j = sid <;> simp [view, e, hd]
  · have := e3 g'.prep ⟨0, 0, 0, 0, 0, 0, 0⟩ h.1
    simp only [Cfg.enter, Cfg.prep, Cfg.key, name, hF] at this ⊢
    rw [this, e2 g'.shared.1.1 _ h.1 rfl]
end MoulinUnaided.Joined.Many
