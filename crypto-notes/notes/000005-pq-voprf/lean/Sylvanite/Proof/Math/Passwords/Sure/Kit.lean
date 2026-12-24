import Sylvanite.Proof.Math.Passwords.RaidClash
import Sylvanite.Proof.Math.Passwords.InstCore
/-! Invariants of any game in the ideal world, under fixed functions, on the paths whose hashes do not collide. -/
open ENNReal
namespace Sylvanite.Pw.Sure
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden.Stray (Local settle_served)
open Raid.Clash (V Frame Apart)
variable [Raid.Channel]
set_option linter.unusedSectionVars false

/-- The function behind a reference. -/
def index (v : V) (ref : Bytes) : Index := (v.keys.idxOf? (some ref)).elim (.other ref none) .own

variable (L : Bytes → Prop) (f : Bytes → Block) (F : Index → Bytes → Bytes → Bytes) (hard : Stretch → Bytes → Bytes → Bytes)
  (ver : Bool)

/-- Calls on the paths whose hashes lie in `L`. -/
def Tr : ∀ q : Pw.Call ℕ ℕ ℕ, V → q.Ans → V → Prop
  | .block b, s, r, t => (r = f b ∧ t = s) ∧ L b
  | .rand n, s, r, t => r.length = n ∧ t = s
  | .hard c a y, s, r, t => r = hard c a y ∧ t = s
  | .oprf .gen, s, r, t => t = { s with keys := s.keys ++ [r.map (·.2.2)] } ∧
      ∀ k ∈ r, k.1 = s.keys.length ∧ some k.2.2 ∉ s.keys ∧ some k.2.2 ∉ s.held
  | .oprf (.corrupt _), s, _, t => t = s
  | .oprf (.evaluate i tag req), s, r, t =>
      t = { s with answers := r.toList.map ((i, tag, req), ·) ++ s.answers }
  | .oprf (.validate _ kref), s, r, t => t = { s with held := s.held ++ [r.map fun _ => kref] } ∧
      ∀ k ∈ r, k = s.held.length
  | .oprf (.blind k tag x), s, r, t => ∃ o, t = { s with sessions := s.sessions ++ [o] } ∧
      ∀ a ∈ r, a.2 = s.sessions.length ∧ ∃ ref, s.held[k]?.join = some ref ∧ o = some ⟨ref, tag, a.1, [x], true⟩
  | .oprf (.finalize j resp), s, r, t => Frame (· = j) s t ∧
      (∀ i z x, s.Served j resp i z → z.inputs = [x] → r = some (F (.own i) z.tag x)) ∧
      (ver → ∀ z x y, s.sessions[j]?.join = some z → z.inputs = [x] → r = some y → y = F (index s z.ref) z.tag x)

theorem tr_local : Local f hard (Tr L f F hard ver) := ⟨fun _ _ _ _ e => e.1, fun _ _ _ _ e => e, fun _ _ _ _ _ _ e => e⟩

theorem settle_ver {pre} {ver : Bool} {f g : Uc.Fn} {z r v is x} (hv : ver) (e : f.settle pre ver z r v = some (is, g))
    (hx : z.inputs = [x]) : is = [f.index z.ref none] := by
  simp only [Fn.settle, Option.bind_eq_bind, hv, hx] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, c, e⟩ := e
    obtain ⟨l, a⟩ : ls.length = 1 ∧ ∀ y ∈ ls, y = none := by simpa [guard] using c
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l
    cases a y (.head _)
    split at e
    all_goals first
      | (cases e; rfl)
      | (split_ifs at e
         · cases e; rfl
         · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; cases e; rfl)

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {Leak G α : Type} {RG : G → Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Simulator M (ef.world ob blank) Leak) (ω : Fns O fun _ : Empty => Unit)

variable (ef blank) in
def fit : ∀ q : (ef.model blank).E ⊕ Pw.X, SumR (ef.model blank).RE (RX O) q → Prop
  | .inr x, r => r = ω (.inl x)
  | _, _ => True

abbrev Sω {β} (P : β → Prop) (c : (ef.model blank).Prog β) : Prop := SP (fun _ => 0) (fit ef blank ω) P c 0

theorem Sω.sound {β} {P : β → Prop} {c : (ef.model blank).Prog β} (h : Sω ω P c) :
    ∀ o ∈ (ef.ev blank ω (alone c)).support, P o := by
  intro o ho
  simp only [Effect.ev, alone, run_subst, PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  refine h.run_fit _ ?_ _ o ho
  rintro (e | x) t o ho
  · trivial
  · change o ∈ PMF.support (PMF.bind (PMF.pure (ω (.inl x), t)) fun o => PMF.pure o) at ho
    simp at ho
    rw [ho]; rfl

theorem ask_ω (x) : Sω (ef := ef) (blank := blank) ω (· = ω (.inl x)) (hon (Comp.ask (R := RX O) x)) :=
  ⟨le_rfl, fun _ e => e⟩

theorem any {β} {P : β → Prop} {c : (ef.model blank).Prog β} (h : SP (fun _ => 0) (fun _ _ => True) P c 0) : Sω ω P c := by
  induction c with
  | pure => exact h
  | query q k ih => exact ⟨le_rfl, fun r _ => ih r (h.2 r trivial)⟩
  | sample p k ih => exact fun b e => ih b (h b e)

theorem sim_view (q) (s : X.σ × Uc.Fn) : Sω ω (fun o => V.of o.2.2 = V.of s.2) (Uc.sim X q s) :=
  any ω ((SP.of_bis (sim_lists X q s)).mono fun _ e => by simp only [V.of, e.1, e.2.1, e.2.2.1, e.2.2.2.1])

def fω (b : Bytes) : Block := ω (.inl (.inl (domain ++ b)))
def Fω (ob : O → Bytes) (i : Index) (t x : Bytes) : Bytes := ob (ω (.inl (.inr (i, t, x))))

abbrev HLog := List (Bytes × Block)

noncomputable def call : ∀ q : Pw.Call ℕ ℕ ℕ, HS X × HLog → (ef.world ob blank).M.Prog (q.Ans × HS X × HLog)
  | .block b, s => (fun o => (o.1, o.2, (domain ++ b, o.1) :: s.2)) <$> hcall hard S X ver (.block b) s.1
  | q, s => (fun o => (o.1, o.2, s.2)) <$> hcall hard S X ver q s.1

def Logged (l : HLog) : Prop := ∀ u ∈ l, u.2 = ω (.inl (.inl u.1))
def Out (l : HLog) : Prop := ∃ b r, (domain ++ b, r) ∈ l ∧ ¬ L b

theorem call_tr (q) (s : HS X × HLog) :
    Sω ω (fun o => (Tr L (fω ω) (Fω ω ob) hard ver q (V.of s.1.2.2) o.1 (V.of o.2.1.2.2) ∨ Out L o.2.2) ∧
      s.2 ⊆ o.2.2 ∧ (Logged ω s.2 → Logged ω o.2.2)) (call hard ver S X q s) := by
  obtain ⟨⟨l, t, g⟩, u⟩ := s
  have sm := sim_view X ω
  rcases q with b | _ | _ | _ | _ | _ | _ | _ | ⟨j, r⟩ <;> simp only [call, hcall, Functor.map_map]
  · refine (ask_ω ω _).map (fun r e => ⟨?_, List.subset_cons_self .., fun h => List.forall_mem_cons.2 ⟨e, h⟩⟩) le_rfl
    by_cases hb : L b
    exacts [.inl ⟨⟨e, rfl⟩, hb⟩, .inr ⟨b, r, .head _, hb⟩]
  · exact (SP.coin _).map fun _ e => ⟨.inl ⟨length_bytes e, rfl⟩, .refl _, id⟩
  · exact ⟨.inl ⟨rfl, rfl⟩, .refl _, id⟩
  all_goals
    refine SP.map (m := 0) ?_ (fun _ e => ⟨.inl e, .refl _, id⟩) le_rfl
    simp only [fcall, Uc.functionality]
  · refine (sm ..).bind fun o e => SP.pure' ?_
    simp only [V.of, V.mk.injEq] at e
    simp only [Tr, V.of, e, Option.map_map]
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.1 hk
    have := (Option.filter_eq_some_iff.1 hk').2
    simp only [decide_eq_true_eq] at this
    exact ⟨rfl, this.1, this.2.1⟩
  · rename_i i
    refine .ite (fun _ => rfl) fun _ => ?_
    exact (sm (.inr (.corrupt i)) (t, { g with corrupt := i :: g.corrupt })).mono fun o e => e
  · refine .ite (fun _ => rfl) fun _ => (sm ..).bind fun _ e => .ite (fun _ => SP.pure' (by simpa [Tr] using e)) fun _ =>
      (sm ..).bind fun _ e' => SP.pure' ?_
    simp only [Uc.Fn.grant] at e'
    simp only [V.of, V.mk.injEq] at e e'
    split_ifs at e' <;> simp [Tr, V.of, e, e']
  · refine (sm ..).bind fun o e => SP.pure' ?_
    simp only [V.of, V.mk.injEq] at e
    simp only [Tr, V.of, e, Option.map_map]
    refine ⟨?_, fun k hk => ?_⟩
    · cases h : o.1.2.filter _ with
      | none => rfl
      | some r =>
        have := (Option.filter_eq_some_iff.1 h).2
        simp [Uc.Fn.wanted] at this
        simp [this.1]
    · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hk; rfl
  · split
    · exact ⟨none, rfl, by simp⟩
    · rename_i ref h
      refine (sm ..).bind fun o e => SP.pure' ?_
      simp only [V.of, V.mk.injEq] at e
      refine ⟨_, by simp only [V.of, e]; rfl, fun k hk => ?_⟩
      obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.1 hk
      refine ⟨rfl, ref, h, ?_⟩
      dsimp only at hk'; rw [hk']; rfl
  · split
    · rename_i h
      exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, fun i z x e => by simp [V.Served, V.of, h] at e, nofun⟩
    rename_i z h
    simp only [top_le_iff, ENat.natCast_ne_top, if_false]
    refine (sm ..).bind fun o e => ?_
    obtain ⟨⟨l', v⟩, t', g'⟩ := o
    simp only [V.of, V.mk.injEq] at e
    have fr : ∀ g'' : Uc.Fn, V.of g'' = V.of { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) } →
        Frame (· = j) (V.of g) (V.of g'') := fun _ x => by
      rw [x]
      exact ⟨e.1, e.2.1, e.2.2.2, by simp [V.of, e], fun k hk => by
        simp only [V.of, e]; exact List.getElem?_set_ne (Ne.symm hk)⟩
    have sv : ∀ i y, (V.of g).Served j r i y → y = z ∧ z.isOpen = true ∧ Uc.Fn.settle S.reqId
        { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) } ver z r v =
        some (z.inputs.map fun _ => .own i, { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) }) :=
      fun i y hy => by
        cases hy.1.symm.trans h
        exact ⟨rfl, hy.2.1, settle_served S.reqId ver (e.1 ▸ hy.2.2.1) (e.2.2.2 ▸ hy.2.2.2)⟩
    dsimp only
    split
    · rename_i n
      exact ⟨fr _ rfl, fun i y x hy _ => by obtain ⟨-, o, st⟩ := sv i y hy; simp [o, st] at n, nofun⟩
    · rename_i is g'' n
      have vg : V.of g'' = V.of { g' with sessions := g'.sessions.set j (some { z with isOpen := false }) } := by
        split_ifs at n
        exact Raid.Clash.settle_view n
      refine SP.map (P := fun ys => ys = (is.zip z.inputs).map fun p => Fω ω ob p.1 z.tag p.2) (m := 0) ?_
        (fun ys hy => ⟨fr _ vg, fun i y x hs hx => ?_, fun hv y x w hs hx hw => ?_⟩) le_rfl
      · generalize is.zip z.inputs = ps
        induction ps with
        | nil => exact SP.pure' rfl
        | cons p ps ih =>
          rw [List.mapM_cons]
          exact SP.bind (m := 0) (P := (· = Fω ω ob p.1 z.tag p.2))
            ((ask_ω ω _).map (fun _ e => by rw [e]; rfl) le_rfl) fun _ e => ih.bind fun _ e' => SP.pure' (by rw [e, e']; rfl)
      · obtain ⟨rfl, o, st⟩ := sv i y hs
        simp only [o, if_true, st, Option.some.injEq, Prod.mk.injEq] at n
        rw [hy, ← n.1, hx]; rfl
      · cases hs.symm.trans h
        split_ifs at n
        rw [hy, settle_ver hv n hx, hx] at hw
        cases hw
        simp only [Fn.index, Fn.owner, index, V.of, e.1]

variable (g : Game G RG α)

noncomputable def step : ∀ q : (M.E ⊕ Bytes) ⊕ (G ⊕ Unit), g.σ ℕ ℕ ℕ × HS X × HLog →
    (ef.model blank).Prog (SumR (SumR M.RE H) (SumR RG fun _ => List Leak) q × (g.σ ℕ ℕ ℕ × HS X × HLog))
  | .inl q, s => (fun o => (o.1, g.tick (Sum.elim M.cost (fun _ => 1) q) s.1, (s.2.1.1, o.2), s.2.2)) <$>
      Uc.sim X (.inl q) s.2.1.2
  | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (g.step q s.1).sim (call hard ver S X) s.2
  | .inr (.inr _), s => .pure (s.2.1.1, s)

noncomputable def whole (A : Adv M Leak G RG α) : (ef.model blank).Prog (α × (g.σ ℕ ℕ ℕ × HS X × HLog)) := do
  let s ← g.init.sim (call hard ver S X) (([], X.init, {}), [])
  A.sim (step hard ver S X g) s

theorem sim_state {Q Q' σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    {h' : ∀ q, τ → Comp Q' R' (R q × τ)} (f : σ → τ) (e : ∀ q s, Prod.map id f <$> h q s = h' q (f s))
    (c : Comp Q R β) (s : σ) : Prod.map id f <$> c.sim h s = c.sim h' (f s) := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => simp only [sim_query, map_bind, ih, ← e, bind_map_left]; rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)

theorem sim_call {β} (c : Hon ℕ ℕ ℕ β) (s) :
    Prod.map id Prod.fst <$> c.sim (call hard ver S X) s = c.sim (hcall hard S X ver) s.1 :=
  sim_state Prod.fst (fun q s => by cases q <;> simp [call]) c s

theorem whole_drop (A) : Prod.map id (fun s => (s.1, s.2.1)) <$> whole hard ver S X g A = hybProg hard S X ver g A := by
  rw [whole, hybProg, map_bind, ← sim_call hard ver S X g.init (([], X.init, {}), [])]
  refine .trans (bind_congr fun s => ?_) (bind_map_left ..).symm
  refine sim_state (h' := hybStep hard S X ver g) _ ?_ A _
  rintro (q | q | q) s
  · exact Functor.map_map ..
  · simp only [step, hybStep, ← sim_call hard ver S X _ s.2]
    refine (Functor.map_map ..).trans (.symm ?_)
    exact Functor.map_map ..
  · rfl

theorem whole_inv {A : Adv M Leak G RG α} (J : g.σ ℕ ℕ ℕ → V → HLog → Prop)
    (h₀ : Sω ω (fun o => J o.1 (V.of o.2.1.2.2) o.2.2) (g.init.sim (call hard ver S X) (([], X.init, {}), [])))
    (hs : ∀ q s (t : HS X × HLog), J s (V.of t.1.2.2) t.2 →
      Sω ω (fun o => J o.1.2 (V.of o.2.1.2.2) o.2.2) ((g.step q s).sim (call hard ver S X) t))
    (ht : ∀ k s v l, J s v l → J (g.tick k s) v l) :
    Sω ω (fun o => J o.2.1 (V.of o.2.2.1.2.2) o.2.2.2) (whole hard ver S X g A) := by
  refine h₀.bind fun s e => ?_
  refine (SP.sim (fit := fun _ _ => True) (fun s : g.σ ℕ ℕ ℕ × HS X × HLog => J s.1 (V.of s.2.1.2.2) s.2.2) ?_
    (.of_cost (Cost.zero A)) e).mono fun _ e => e.2
  rintro (q | q | q) s e
  · exact (sim_view X ω ..).map (fun o x => And.intro trivial (ht _ _ _ _ (x ▸ e))) le_rfl
  · exact (hs q _ _ e).map (fun _ e => ⟨trivial, e⟩) le_rfl
  · exact ⟨trivial, e⟩

theorem party_logged {β} (c : Hon ℕ ℕ ℕ β) (t : HS X × HLog) (h : Logged ω t.2) :
    Sω ω (fun o => Logged ω o.2.2) (c.sim (call hard ver S X) t) :=
  (SP.sim (fit := fun _ _ => True) (fun t : HS X × HLog => Logged ω t.2)
    (fun q t h => (call_tr (fun _ => True) hard ver S X ω q t).mono fun _ e => ⟨trivial, e.2.2 h⟩)
    (.of_cost (Cost.zero c)) h).mono fun _ e => e.2

theorem scost_of_map {Q β γ : Type} {R : Q → Type} {w : Q → ℕ} {g : β → γ} {c : Comp Q R β} {n}
    (h : SCost w (g <$> c) n) : SCost w c n := by
  induction c generalizing n with
  | pure a => trivial
  | query q k ih => exact ⟨h.1, fun r e => ih r (h.2 r e)⟩
  | sample p k ih => exact fun b e => ih b (h b e)

/-- A game whose invariant excludes a win is won only after a collision. -/
theorem hybrid_le {l : Loss} (h : Laws (ef.model blank) l) {A : Adv M Leak G RG α} {T}
    (hc : SCost (Sum.elim (ef.model blank).cost fun _ => 1) (hybProg hard S X ver g A) T)
    (I : (Bytes → Prop) → (Bytes → Block) → (Index → Bytes → Bytes → Bytes) → g.σ ℕ ℕ ℕ → V → Prop)
    (h₀ : ∀ L f F, Along (Tr L f F hard ver) (I L f F) g.init ⟨[], [], [], []⟩)
    (hs : ∀ L f F, Apart L f → ∀ q s v, I L f F s v → Along (Tr L f F hard ver) (fun o => I L f F o.2) (g.step q s) v)
    (ht : ∀ L f F k s v, I L f F s v → I L f F (g.tick k s) v) (hj : ∀ L f F a s v, I L f F s v → g.judge a s = false) :
    hybrid hard S X ver g A true ≤ l.coll (T + 2) := by
  classical
  rw [← whole_drop] at hc
  set c := (whole hard ver S X g A).prune
  have keep {ω : Fns O fun _ : Empty => Unit} {P} (x : Sω ω P (whole hard ver S X g A)) :
      ∀ o ∈ (ef.ev blank ω (alone c)).support, P o := fun o ho =>
    x.sound ω o (by rwa [Effect.ev, alone, run_subst_prune] at ho)
  have lg (ω : Fns O fun _ : Empty => Unit) := keep (whole_inv hard ver S X ω g (A := A) (fun _ _ l => Logged ω l)
    (party_logged hard ver S X ω _ _ (by simp [Logged])) (fun _ _ t e => party_logged hard ver S X ω _ t e) fun _ _ _ _ e => e)
  have hd : Model.Hashes (alone (G := Empty) (RG := fun _ => Unit) c) T :=
    Cost.subst (fun q => Cost.ask _) (SP.prune (scost_of_map hc))
  have cp := Raid.coll_pair h.collH hd (fun o => o.2.2.2.map (Prod.map id (first num(digestBytes)))) fun ω o ho x m => by
    obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    exact congrArg (first num(digestBytes)) (lg ω o ho y m')
  have e : hybrid hard S X ver g A true =
      Pr (runP (ef.model blank) (alone (G := Empty) (RG := fun _ => Unit) c)) fun o => g.judge o.1 o.2.1 := by
    rw [hybrid, ← whole_drop, ← pr_true_eq, runP_alone]
    have : (ef.model blank).run c = (ef.model blank).run (whole hard ver S X g A) := by
      simp only [c, Model.run, Comp.run_prune]
    rw [this]
    erw [Model.run_map', Model.run_map']
    simp only [Privacy.Pr_map]
    rfl
  rw [e]
  set E : α × (g.σ ℕ ℕ ℕ × HS X × HLog) → Prop := fun o => ∃ u ∈ o.2.2.2.map (Prod.map id (first num(digestBytes))),
    ∃ v ∈ o.2.2.2.map (Prod.map id (first num(digestBytes))), u.1 ≠ v.1 ∧ u.2 = v.2
  have z : Pr (runP (ef.model blank) (alone (G := Empty) (RG := fun _ => Unit) c))
      (fun o => g.judge o.1 o.2.1 ∧ ¬ E o) ≤ 0 := transfer₀ fun ω => (pr_eq_zero fun o ho ⟨w, nc⟩ => by
    set N : Bytes → Prop := fun b => ∃ r, (domain ++ b, r) ∈ o.2.2.2
    have ap : Apart N (fω ω) := fun x y ⟨r, hx⟩ ⟨r', hy⟩ e => by_contra fun ne =>
      nc ⟨_, List.mem_map_of_mem hx, _, List.mem_map_of_mem hy, fun e => ne (List.append_cancel_left e), by
        simp only [Prod.map_snd]
        rw [show r = _ from lg ω o ho _ hx, show r' = _ from lg ω o ho _ hy]; exact e⟩
    have esc {β} {Φ : β → V → Prop} {p : Hon ℕ ℕ ℕ β} {t : HS X × HLog}
        (x : Along (Tr N (fω ω) (Fω ω ob) hard ver) Φ p (V.of t.1.2.2) ∨ Out N t.2) :=
      Along.esc (fun t : HS X × HLog => V.of t.1.2.2) (fun t => Out N t.2)
        (fun q t => (call_tr N hard ver S X ω q t).mono fun _ e =>
          ⟨e.1, fun ⟨b, r, m, n⟩ => ⟨b, r, e.2.1 m, n⟩⟩) x
    have := keep (whole_inv hard ver S X ω g (A := A) (fun s v l => I N (fω ω) (Fω ω ob) s v ∨ Out N l)
      (esc (.inl (h₀ ..))) (fun q s t e => esc (e.imp_left (hs _ _ _ ap q s _))) fun _ _ _ _ e => e.imp_left (ht _ _ _ _ _ _)) o ho
    rw [hj _ _ _ _ _ _ (this.resolve_right fun ⟨b, r, m, n⟩ => n ⟨r, m⟩)] at w
    cases w).le
  refine le_trans (Privacy.Pr_mono _ fun o _ e => ?_) ((Privacy.Pr_or _ _ _).trans (add_le_add z cp)) |>.trans (zero_add _).le
  by_cases t : E o
  exacts [.inr t, .inl ⟨e, t⟩]

end Sylvanite.Pw.Sure
