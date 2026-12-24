import MoulinHelped.Proof.LinkPlaceArc
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop.Key (avg_bind')
variable {G : Setup} {β γ ι : Type} {k : Kit G} {g : Fixed} {x : Vault G}
def Local (k : Kit G) (g : Fixed) (x : Vault G) (q : Low G β) : Prop :=
  ∀ s', ∃ ν : PMF (β × HiddenStore G), ∀ z T H, rr k g x q (z, s', T) H = avg ν fun y => H (y.1, z, y.2, T)
theorem Local.pure (v : β) : Local k g x (Pure.pure v) := fun s' => ⟨.pure (v, s'), fun _ _ _ => by rw [rr_pure, avg_pure]⟩
theorem Local.safely (y : SecretCall G) : Local k g x (MoulinHelped.safely y) := fun s' => ⟨fixed (gc g) (s'.answer k y), fun z T _ => rr_safely k g x y (z, s', T) _⟩
theorem Local.bind {q : Low G β} {f : β → Low G γ} (h : Local k g x q) (h' : ∀ v, Local k g x (f v)) : Local k g x (q >>= f) := fun s' => by
  obtain ⟨ν, e⟩ := h s'
  choose ν' e' using h'
  exact ⟨ν.bind fun y => ν' y.1 y.2, fun z T H => by simp only [rr_bind, e, e', avg_bind']⟩
theorem Local.mapM {f : ι → Low G β} (h : ∀ i, Local k g x (f i)) (L : List ι) : Local k g x (L.mapM f) := by
  induction L with
  | nil => exact .pure _
  | cons i L ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => .pure _
theorem Core.rekey {S K K' O U D} {t : Tri G} (c : Core S K O U D t) (h : ∀ J, J ∈ K ↔ J ∈ K') : Core S K' O U D t :=
  ⟨c.same, c.look, c.held, fun T m J => (c.keys T m J).trans (h J), c.free, c.used, c.good, c.shift⟩
end MoulinHelped.Linking.Place
namespace MoulinHelped.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place
open Moulin.Engine (nth)
open Common.Hop (avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {x : Vault G} {s s₀ : HiddenStore G} {l : Link G} {j : Party G} {h : Bool}
  {S : Place → Place → Prop} {K : List (SessionId G)} {O : Place → Ent G → Prop} {U D : Place → Prop}

def piece (l : Link G) (j : Party G) (x y : Drawn) : Vals :=
  fun n => (if l.party < j then 1 else -1 : Twin) * (((nth x n : ℕ) : Fp), ((nth y n : ℕ) : Fq))
def late1 (l : Link G) (j : Party G) (h : Bool) : Low G Drawn :=
  safely (.onlinePad (l.keys j) [l.digest, l.task.part (min l.party j), l.task.part (max l.party j)] h)
def padOne (l : Link G) (j : Party G) : Low G Vals := late1 l j false >>= fun x => late1 l j true >>= fun y => pure (piece l j x y)
theorem pads_eq (ideal : Bool) : l.pads ideal = List.sum <$> (((l.task.signers.erase l.party).sort (· ≤ ·)).filter fun j =>
    l.party ∈ l.task.signers ∧ (¬ ideal ∨ j ∈ G.corrupt)).mapM (padOne l) := by
  unfold Link.pads; congr 2; funext j
  have : (if l.party < j then [l.party, j] else [j, l.party]).map l.task.part = [l.task.part (min l.party j), l.task.part (max l.party j)] := by
    split_ifs with c
    exacts [by rw [min_eq_left c.le, max_eq_right c.le]; rfl, by rw [min_eq_right (not_lt.1 c), max_eq_left (not_lt.1 c)]; rfl]
  simp only [padOne, late1, seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  erw [this]; rfl
structure PScene (s : HiddenStore G) (K : List (SessionId G)) (O : Place → Ent G → Prop) (U : Place → Prop) (l : Link G) : Prop where
  key : padKey l ∈ K
  own : ∀ j ∈ mates l, ∀ h, O (ppt s l j h) (pent l j h) ∧ (∀ q, O q (pent l j h) → q = ppt s l j h) ∧
    (∀ e, O (ppt s l j h) e → e = pent l j h) ∧ U (ppt s l j h)
  hid : ∀ j ∈ mates l, ∃ c, pairOf s l j = some (.inl c)
  seen : ∀ j ∈ l.task.signers ∩ G.corrupt, ∃ b, pairOf s l j = some (.inr b)
def PMid (S : Place → Place → Prop) (K : List (SessionId G)) (O : Place → Ent G → Prop) (U D : Place → Prop) (s₀ : HiddenStore G) (t : Tri G) : Prop := Core S K O U D t ∧ Grow s₀ t.1
theorem sim_hid (sc : PScene s K O U l) (m : j ∈ mates l) (gr : Grow s s₀) : Sim k g x (late1 l j h) (pure (0 : Drawn)) (PMid S K O U D s₀)
    fun v _ t => PMid S K O U D s₀ t ∧ Has t.1 (ppt s l j h) h v := Sim.of fun t ⟨c, gt⟩ => by
  have ps : t.1.pairs = s.pairs := by rw [(gr.trans gt).1]
  obtain ⟨c', po⟩ := sc.hid j m
  obtain ⟨o1, o2, o3, o4⟩ := sc.own j m h
  refine Sim.unsample (.lone fun t' q F F' hF => ?_)
  subst q
  have := draws_left (g := g) (e := pent l j h) c o1 sc.key o2 o3 o4 nofun (fun _ w => absurd w.1 (by show (1 : Fin 3) ≠ 2; decide)) F
    (fun s' => F' (0, s')) fun v t₁ c₁ g₁ has => hF v 0 t₁ ⟨⟨c₁, gt.trans g₁⟩, has⟩
  simp only [ppt, po, Option.bind_some, Sum.getLeft?_inl, Option.getD_some] at this
  simp only [Linking.plain, HiddenStore.answer, ps, getD_of po, Sum.elim_inl, avg_pure]
  exact this
theorem sim_seen (sc : PScene s K O U l) (m : j ∈ l.task.signers ∩ G.corrupt) (gr : Grow s s₀) : Sim k g x (late1 l j h) (late1 l j h) (PMid S K O U D s₀)
    fun v v' t => v = v' ∧ PMid S K O U D s₀ t := Sim.of fun t ⟨c, gt⟩ => by
  have ps : t.1.pairs = s.pairs := by rw [(gr.trans gt).1]
  have ps' : t.2.1.pairs = s.pairs := by rw [c.same, ps]
  obtain ⟨b, po⟩ := sc.seen j m
  refine sim_same (by simp) ((fun u i => u.draw (modulus h) i) <$> HiddenStore.prfAt 1 (.inr b) "pad"
    ([l.digest, l.task.part (min l.party j), l.task.part (max l.party j)] ++ [le 8 (modulus h)])) ?_ ?_ fun v => ⟨rfl, c, gt⟩
  · simp only [HiddenStore.answer, ps, getD_of po, Sum.elim_inr, HiddenStore.drawn, Functor.map_map]
  · simp only [HiddenStore.answer, ps', getD_of po, Sum.elim_inr, HiddenStore.drawn, Functor.map_map]
def Agree (s : HiddenStore G) (l : Link G) (s₁ : HiddenStore G) (T : Tabs G) : Prop :=
  ∀ j ∈ mates l, ∀ h v, Has s₁ (ppt s l j h) h v → valE T (pent l j h) = v
def signed (l : Link G) (T : Tabs G) (j : Party G) : Vals := piece l j (valE T (pent l j false)) (valE T (pent l j true))
theorem sim_pads (sc : PScene s K O U l) (M : List (Party G)) : (∀ j ∈ M, j ∈ l.task.signers.erase l.party) → ∀ {s₀}, Grow s s₀ →
    Sim k g x (M.mapM (padOne l)) ((M.filter (· ∈ G.corrupt)).mapM (padOne l)) (PMid S K O U D s₀) fun r r' t => PMid S K O U D s₀ t ∧
      ∀ T, Agree s l t.1 T → r.sum = ((M.filter (· ∉ G.corrupt)).map (signed l T)).sum + r'.sum := by
  induction M with
  | nil => exact fun _ _ _ => Sim.pure fun t c => ⟨c, fun _ _ => by simp⟩
  | cons j M ih =>
    intro sub s₀ gr
    have mj := mem_erase.1 (sub j (by simp))
    have ih' {s₁} (g₁ : Grow s s₁) := ih (fun i h => sub i (by simp [h])) g₁
    rw [List.mapM_cons]
    by_cases c : j ∈ G.corrupt
    · rw [List.filter_cons_of_pos (by simpa using c), List.filter_cons_of_neg (by simpa using c), List.mapM_cons]
      have m := mem_inter.2 ⟨mj.2, c⟩
      refine Sim.bind (Q := fun v v' t => v = v' ∧ PMid S K O U D s₀ t) ((sim_seen sc m gr).bind fun v v' => Sim.of fun t ⟨e, p⟩ =>
        ((sim_seen sc m gr).mono (fun t' (q : t' = t) => q ▸ p) fun _ _ _ h => h).bind fun w w' => Sim.pure fun t₂ ⟨e', p'⟩ => ⟨by rw [e, e'], p'⟩)
        fun v v' => Sim.of fun t ⟨e, p⟩ => ((ih' gr).mono (fun t' (q : t' = t) => q ▸ p) fun _ _ _ h => h).bind fun r r' => Sim.pure fun t₂ ⟨p', u⟩ =>
          ⟨p', fun T a => ?_⟩
      rw [List.sum_cons, List.sum_cons, u T a, e]; abel
    · rw [List.filter_cons_of_neg (by simpa using c), List.filter_cons_of_pos (by simpa using c)]
      have m : j ∈ mates l := mem_erase.2 ⟨mj.1, mem_sdiff.2 ⟨mj.2, c⟩⟩
      have two : Sim k g x (padOne l j) (pure ()) (PMid S K O U D s₀) fun y _ t => PMid S K O U D s₀ t ∧
          ∃ v w, y = piece l j v w ∧ Has t.1 (ppt s l j false) false v ∧ Has t.1 (ppt s l j true) true w := by
        have := (sim_hid (k := k) (g := g) (x := x) (S := S) (D := D) (h := false) sc m gr).bind (f := fun v => late1 l j true >>= fun y => pure (piece l j v y))
          (f' := fun _ => pure (0 : Drawn) >>= fun _ => pure ()) (Q' := fun y _ t => PMid S K O U D s₀ t ∧
            ∃ v w, y = piece l j v w ∧ Has t.1 (ppt s l j false) false v ∧ Has t.1 (ppt s l j true) true w)
          fun v _ => Sim.of fun t₁ ⟨⟨c₁, g₁⟩, a⟩ => ((sim_hid sc m (gr.trans g₁)).mono (fun t' (q : t' = t₁) => by subst q; exact ⟨c₁, .refl _⟩)
            fun _ _ _ h => h).bind fun w _ => Sim.pure fun t₂ ⟨⟨c₂, g₂⟩, b⟩ => ⟨⟨c₂, g₁.trans g₂⟩, v, w, rfl, a.grow g₂, b⟩
        simp only [LawfulMonad.pure_bind] at this; exact this
      refine two.left fun y => Sim.of fun t₁ ⟨⟨c₁, g₁⟩, v, w, e, a, b⟩ => ?_
      rw [← bind_pure ((M.filter _).mapM _)]
      refine ((ih' (gr.trans g₁)).mono (fun t' (q : t' = t₁) => by subst q; exact ⟨c₁, .refl _⟩) fun _ _ _ h => h).bind
        fun r r' => Sim.pure fun t₂ ⟨⟨c₂, g₂⟩, u⟩ => ⟨⟨c₂, g₁.trans g₂⟩, fun T ag => ?_⟩
      rw [List.sum_cons, List.map_cons, List.sum_cons, u T ag, signed, ag j m _ _ (a.grow g₂), ag j m _ _ (b.grow g₂), e, add_assoc]
theorem signed_eq (T : Tabs G) : signed l T j = if l.party < j then nth (tab T (padKey l) l.party j .online) else -nth (tab T (padKey l) j l.party .online) := by
  funext n
  have one (a : Fin (2 ^ 21) → Twin) : ((((nth (halfOf false a) n : ℕ) : Fp), ((nth (halfOf true a) n : ℕ) : Fq)) : Twin) = nth a n := by
    unfold nth; split_ifs <;> simp [halfOf]
  unfold signed piece valE valT pent
  split_ifs with c
  · simp only [min_eq_left c.le, max_eq_right c.le, one, one_mul]
  · simp only [min_eq_right (not_lt.1 c), max_eq_left (not_lt.1 c), one, neg_one_mul, Pi.neg_apply]
theorem sum_signed (kp : l.party ∈ l.task.signers \ G.corrupt) (T : Tabs G) :
    ((((l.task.signers.erase l.party).sort (· ≤ ·)).filter (· ∉ G.corrupt)).map (signed l T)).sum =
      padOver l.party (l.task.signers \ G.corrupt) (fun i => (tab T (padKey l) l.party i, tab T (padKey l) i l.party)) .online := by
  rw [← List.sum_toFinset _ ((sort_nodup ..).filter _), padOver, if_pos kp]
  refine sum_congr (by ext j; simp; tauto) fun j _ => signed_eq T
theorem local_pads (M : List (Party G)) : Local k g x (M.mapM (padOne l)) :=
  .mapM (fun _ => Local.bind (.safely _) fun _ => Local.bind (.safely _) fun _ => .pure _) _
end MoulinHelped.Fast.Link
