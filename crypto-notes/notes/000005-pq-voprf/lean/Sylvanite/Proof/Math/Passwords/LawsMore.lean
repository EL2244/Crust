import Sylvanite.Proof.Math.Passwords.ToolsFlat
import Sylvanite.Proof.Math.Final.AverageRom
/-! Collision laws, and their form for lists in models that are an average over fixed functions. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc
open _root_.Sylvanite.Comp hiding pure

section
variable {Q S K α : Type} {R : Q → Type} (M : Model Q R)

/-- Two distinct members of `S` with the same value `f` of the oracle at `ι`. -/
def Coll (ι : S → Q) (f : ∀ s, R (ι s) → K) (loss : ℕ → ℝ≥0∞) : Prop :=
  ∀ (c : M.Prog (S × S)) (T : ℕ), c.Cost (Sum.elim M.cost fun _ => 1) T →
    Pr (M.run (do
      let s ← c
      let a ← hon (f s.1 <$> Comp.ask (ι s.1))
      let b ← hon (f s.2 <$> Comp.ask (ι s.2))
      pure (s, a, b))) (fun o => o.1.1 ≠ o.1.2 ∧ o.2.1 = o.2.2) ≤ loss T

/-- Distinct members with equal values. -/
def Clash (l : List S) (ks : List K) : Prop := ∃ p ∈ l.zip ks, ∃ q ∈ l.zip ks, p.1 ≠ q.1 ∧ p.2 = q.2

variable {M} {ι : S → Q} {f : ∀ s, R (ι s) → K} {loss : ℕ → ℝ≥0∞}

theorem eval_mapM (H : ∀ q, R q) (l : List S) :
    (l.mapM fun s => (f s <$> Comp.ask (ι s) : Comp Q R K)).eval H = PMF.pure (l.map fun s => f s (H (ι s))) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

theorem cost_mapM {G : Type} {RG : G → Type} {w : G → ℕ} {g : S → Comp G RG K} (h : ∀ s, (g s).Cost w 1)
    (l : List S) : (l.mapM g).Cost w l.length := by
  induction l with
  | nil => exact .pure _ _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a).bind' (fun _ => ih.bind (m := 0) fun _ => .pure _ _) (by simp; omega)

theorem hon_mapM (g : S → Comp Q R K) (l : List S) :
    (l.mapM fun s => (hon (g s) : M.Prog K)) = hon (l.mapM g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, ih, hon_bind]; rfl

/-- The law for lists: among at most `n` members that a program names, two collide with probability at most
`loss (T + n)`. -/
theorem Coll.list [Nonempty S] {ok} (hM : M.Pointwise ok) (h : Coll M ι f loss) {c : M.Prog (α × List S)}
    {T n : ℕ} (hc : c.Cost (Sum.elim M.cost fun _ => 1) T) :
    Pr (M.run (do
      let o ← c
      let ks ← o.2.mapM fun s => hon (f s <$> Comp.ask (ι s))
      pure (o, ks))) (fun r => r.1.2.length ≤ n ∧ Clash r.1.2 r.2) ≤ loss (T + n) := by
  classical
  let d : S × S := Classical.arbitrary _
  let pick (l : List S) (ks : List K) : S × S :=
    if h : Clash l ks then (h.choose.1, h.choose_spec.2.choose.1) else d
  let k (o : α × List S) : Comp Q R (S × S) :=
    if o.2.length ≤ n then pick o.2 <$> o.2.mapM fun s => f s <$> Comp.ask (ι s) else pure d
  have hk : (c >>= fun o => (hon (k o) : M.Prog _)).Cost (Sum.elim M.cost fun _ => 1) (T + n) :=
    hc.bind fun o => Cost.subst (w := fun _ => 1) (fun q => Cost.ask (R := SumR M.RE R) (.inr q)) <| by
      simp only [k]; split_ifs with hl
      · exact ((cost_mapM (fun s => (Cost.ask (w := fun _ => 1) (ι s)).map _) _).map _).mono hl
      · exact .pure _ _
  refine le_trans ?_ (h _ _ hk)
  refine (hM.pr_le (ε := 0) fun H _ τ e t => ?_).trans_eq (add_zero _)
  have e1 := at_run_bind_hon H e t c fun o =>
    (fun ks => (o, ks)) <$> o.2.mapM fun s => f s <$> Comp.ask (ι s)
  have e2 := at_run_bind_hon H e t c fun o => k o >>= fun s => (f s.1 <$> Comp.ask (ι s.1)) >>= fun a =>
    (f s.2 <$> Comp.ask (ι s.2)) >>= fun b => pure (s, a, b)
  simp only [hon_mapM]
  simp only [hon_bind, hon_map] at e1 e2
  erw [e1, bind_assoc', add_zero]
  simp only [hon_map]
  erw [e2]
  rw [pr_bind_ex, pr_bind_ex]
  refine ex_mono _ fun o _ => ?_
  rw [eval_map, eval_mapM, PMF.pure_map, Privacy.Pr_pure]
  split_ifs with hb
  · have hp : pick o.2 (o.2.map fun s => f s (H (ι s))) = (_, _) := dif_pos hb.2
    have hz : ∀ p ∈ o.2.zip (o.2.map fun s => f s (H (ι s))), p.2 = f p.1 (H (ι p.1)) := by
      intro p hp
      rw [← List.map_prod_left_eq_zip, List.mem_map] at hp
      obtain ⟨q, -, rfl⟩ := hp; rfl
    obtain ⟨h1, h2, h3, h4⟩ := And.intro hb.2.choose_spec.1 hb.2.choose_spec.2.choose_spec
    simp only [k, if_pos hb.1, eval_bind, eval_map, eval_mapM, PMF.pure_map, PMF.pure_bind, eval_ask, hp]
    erw [Privacy.Pr_pure, if_pos ⟨h3, (hz _ h1).symm.trans (h4.trans (hz _ h2))⟩]
  · exact zero_le

variable {P : Type} {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

theorem cost_private {c : M.Adv P RP α} {T : ℕ} (hc : Hashes c T) (L) :
    (serve (fun p L => Comp.coin (ro (unif RP) p L)) c L).Cost (Sum.elim M.cost fun _ => 1) T :=
  Cost.sim (by
    rintro (q | p) L
    · exact (Cost.ask (R := SumR M.RE R) q).map _
    · exact Cost.coin _ _) hc L

theorem runP_bind_alone {β : Type} (c : M.Adv P RP α) (k : α → M.Prog β) :
    runP M (c >>= fun a => alone (k a)) =
      M.run ((Prod.fst <$> serve (fun p L => Comp.coin (ro (unif RP) p L)) c []) >>= k) := by
  simp [runP]

/-- The same with a private function. -/
theorem Coll.listP [Nonempty S] {ok} (hM : M.Pointwise ok) (h : Coll M ι f loss)
    {c : M.Adv P RP (α × List S)} {T n : ℕ} (hc : Hashes c T) :
    Pr (runP M (do
      let o ← c
      let ks ← o.2.mapM fun s => alone (hon (f s <$> Comp.ask (ι s)))
      pure (o, ks))) (fun r => r.1.2.length ≤ n ∧ Clash r.1.2 r.2) ≤ loss (T + n) := by
  have hm : ∀ (g : S → M.Prog K) (l : List S),
      (l.mapM fun s => (alone (g s) : M.Adv P RP K)) = alone (l.mapM g) := fun g l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, ih, alone_bind]; rfl
  refine le_of_eq_of_le ?_ (h.list hM (n := n) ((cost_private hc []).map Prod.fst))
  rw [← runP_bind_alone]
  simp only [hm, alone_bind]
  rfl
end

variable {O : Type} [Fintype O] [Nonempty O]

/-- Two points with the same bytes. -/
abbrev CollP (M : Model X (RX O)) (bytes : O → Bytes) := Coll M (S := Point) Sum.inr fun _ => bytes
/-- Two strings with the same first `digestBytes` bytes, in the ideal world and in the real one. -/
abbrev CollH (M : Model X (RX O)) := Coll M (S := Bytes) Sum.inl fun _ => first num(digestBytes)
abbrev CollB (M : Model Bytes H) := Coll M (S := Bytes) id fun _ => first num(digestBytes)

omit [Fintype O] [Nonempty O] in
theorem Laws.collH {M : Model X (RX O)} {L : Loss} (h : Laws M L) : CollH M L.coll := fun c T hc => by
  have := h.coll (P := Empty) (RP := fun _ => Unit) (alone c) T
    (Cost.subst (fun q => Cost.ask (R := SumR (SumR M.RE (RX O)) (fun _ => Unit)) (.inl q)) hc)
  rw [← pr_true_eq] at this
  refine le_of_eq_of_le ?_ this
  have e : ∀ k : Bytes × Bytes → M.Prog Bool, runP M ((alone c : M.Adv Empty (fun _ => Unit) _) >>= fun s =>
      alone (k s)) = M.run (c >>= k) := fun k => by simp [runP]
  erw [show (alone c >>= fun s => blk M s.1 >>= fun b => blk M s.2 >>= fun b' =>
      pure (decide (s.1 ≠ s.2 ∧ first num(digestBytes) b = first num(digestBytes) b'))) = (alone c : M.Adv Empty (fun _ => Unit) _) >>= fun s =>
      alone ((fun o : (Bytes × Bytes) × Bytes × Bytes => decide (o.1.1 ≠ o.1.2 ∧ o.2.1 = o.2.2)) <$>
        (hon (first num(digestBytes) <$> Comp.ask (R := RX O) (.inl s.1)) >>= fun a =>
          hon (first num(digestBytes) <$> Comp.ask (R := RX O) (.inl s.2)) >>= fun b => pure (s, a, b))) from rfl, e,
    ← map_bind, run_map', Privacy.Pr_map]
  simp only [decide_eq_true_eq]

theorem Effect.pointwise (ef : Effect O) (blank : O) : (ef.model blank).Pointwise fun _ => True :=
  Pointwise.extend _ _ _ Pointwise.rom

/-- At most `n` strings; two of them collide. -/
theorem coll_list {ef : Effect O} {blank : O} {L : Loss} (h : Laws (ef.model blank) L) {P α : Type}
    {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    {c : (ef.model blank).Adv P RP (α × List Bytes)} {T n : ℕ} (hc : Hashes c T) :
    Pr (runP _ (do
      let o ← c
      let ks ← o.2.mapM fun s => first num(digestBytes) <$> blk _ s
      pure (o, ks))) (fun r => r.1.2.length ≤ n ∧ Clash r.1.2 r.2) ≤ L.coll (T + n) := by
  simpa only [blk, hon_map, alone_map] using h.collH.listP (ef.pointwise blank) (n := n) hc

end Sylvanite.Pw
