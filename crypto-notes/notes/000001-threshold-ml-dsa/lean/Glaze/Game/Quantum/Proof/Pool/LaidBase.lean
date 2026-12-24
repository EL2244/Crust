import Glaze.Game.Quantum.Proof.Pool.Plan
import Glaze.Game.Proof.Pool.Layered
/-! # The layered game as code on one family of oracles -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Laying
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat SecSt BaseSt Point upper coinLayer calling base)
open Hybrid.Lay renaming Sim → Paired
open Hybrid.Lay (Cp Host Keys put put_self put_ne ro_eq TopSt)
variable {Γ : Setting} {α β Z : Type} {V : Z → Type} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)

/-- The tables of the layered game. -/
inductive Old (Γ : Setting) (Z : Type) | ora (z : Ora Γ) | pub (z : Ora₂ Γ) | com (p : Point Γ) | toss (z : Ora₂ Γ) | hash (y : Bytes) | own (z : Z)
abbrev Old.Ans (V : Z → Type) : Old Γ Z → Type | ora z => z.Ans | pub z | toss z => z.Ans | com _ => Dig | hash _ => Out | own z => V z
def Old.law (ν : (z : Z) → PMF (V z)) : (y : Old Γ Z) → PMF (y.Ans V)
  | ora z => z.law | pub z | toss z => z.law | com _ => Common.unif Dig | hash _ => Common.unif Out | own z => ν z
abbrev On (V : Z → Type) (Γ : Setting) := Prog (Old Γ Z) (Old.Ans V)
def old (y : Old Γ Z) : On V Γ (y.Ans V) := call y
def padded (K : Keys Γ) (x : PadOp Γ) : On V Γ Coin :=
  if x.2.1 = x.2.2.1 then pure 0 else old (.pub (.pads (K (min x.2.1 x.2.2.1) (max x.2.1 x.2.2.1)) x.1 (min x.2.1 x.2.2.1) (max x.2.1 x.2.2.1) x.2.2.2))
/-- The base, with its tables in the oracles. -/
def desk (K : Keys Γ) : (x : PadOp Γ ⊕ Rest Γ) → SecSt Γ → On V Γ (Two (fun _ => Coin) Rest.Ans x × SecSt Γ)
  | .inl x, s => (·, s) <$> padded K x
  | .inr (.inl (.ora z)), s => (·, s) <$> old (.ora z)
  | .inr (.inl (.pub z)), s => (·, s) <$> old (.pub z)
  | .inr (.inl (.key a b)), s => pure (if a ∈ C ∨ b ∈ C then K (min a b) (max a b) else 0, s)
  | .inr (.inl (.mask a b ct n)), s => if a = b then pure (0, s) else (·, s) <$> old (.ora (.mask (K (min a b) (max a b)) ct n))
  | .inr (.inl (.check id v a b)), s => if a = b then pure (0, s) else (·, s) <$> old (.pub (.checkPad (K (min a b) (max a b)) id v (min a b) (max a b)))
  | .inr (.inl (.known id a b n)), s => if a ∈ C ∨ b ∈ C then (·, s) <$> padded K (id, a, b, n) else pure (0, s)
  | .inr (.inr (.inl (.ask z))), s => (fun v => (v, { s with seen := update s.seen z (some v) })) <$> old (.com z)
  | .inr (.inr (.inl (.make h x))), s => do
    let r ← cell s.names h (sample (Common.unif B32))
    (fun v => (v, { s with names := r.2, made := update s.made h (some (x, v)) })) <$> old (.com (h, x, r.1))
  | .inr (.inr (.inl (.show h))), s => (fun r => (r.1, { s with
      names := r.2, seen := (s.made h).elim s.seen fun m => update s.seen (h, m.1, r.1) (some m.2) })) <$> cell s.names h (sample (Common.unif B32))
  | .inr (.inr (.inl .seen)), s => pure (s.seen, s)
  | .inr (.inr (.inr (.ask z))), s => (·, s) <$> old (.toss z)
  | .inr (.inr (.inr (.fix ..))), s | .inr (.inr (.inr (.ready ..))), s => pure ((), s)
abbrev Kept (Γ : Setting) := Up Γ × CoinSt Γ × SecSt Γ
def layers (K : Keys Γ) : (x : Mid Γ ⊕ Bytes) → Kept Γ → On V Γ (Two Mid.Ans (fun _ => Out) x × Kept Γ)
  | .inr y, s => (·, s) <$> old (.hash y)
  | .inl x, s => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((upper C Qa Qr x s.1).serve (coinLayer C false) s.2.1).serve (desk C K) s.2.2
abbrev Caller (Γ : Setting) := Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)
def host (u : Setup Γ) : (x : Move (scheme₂ Γ) ⊕ Z) → Caller Γ × Kept Γ → On V Γ (Two Move.Reply V x × Caller Γ × Kept Γ)
  | .inl x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (calling C Qa Qs Qr u.key x s.1).serve (layers C Qa Qr u.2.2) s.2
  | .inr z, s => (·, s) <$> old (.own z)
def verdict (u : Setup Γ) (f : Forgery (types Γ)) (w : Log (scheme₂ Γ)) : Hybrid.Top Γ Prop :=
  ((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨w, fun i => (dealt u.key u.2.1 0 i, fun _ => none), {}⟩).via Hybrid.oracles
def first (u : Setup Γ) : Caller Γ := (⟨(handed C u).1, C.toList.map .corrupt⟩, fun i => ({}, { key := u.2.1.heldBy i, pair := 0 }))
/-- The layered game around a program, from the deal on. -/
def laidRun (u : Setup Γ) (p : Prog (Move (scheme₂ Γ) ⊕ Z) (Two Move.Reply V) (Forgery (types Γ))) : On V Γ Prop :=
  p.serve (host C Qa Qs Qr u) (first C u, {}, {}, {}) >>= fun r => Prod.fst <$> (verdict Qa Qs Qr u r.1 r.2.1.1).serve (layers C Qa Qr u.2.2) r.2.2

/-! ## The tables of the hosts stand in one table -/
def joined (H : Bytes → Option Out) (T : Tab V) (b : BaseSt Γ) : Tab (Old.Ans (Γ := Γ) V)
  | .ora z => b.1.ora z | .pub z => b.1.pub z | .com p => b.2.1.table p | .toss z => b.2.2.table z | .hash y => H y | .own z => T z
structure Fit (K : Keys Γ) (H : Bytes → Option Out) (T : Tab V) (b : BaseSt Γ) (t : SecSt Γ × Tab (Old.Ans (Γ := Γ) V)) : Prop where
  key : b.1.K = K
  tossed : b.2.2.tossed = fun _ => none
  names : t.1.names = b.2.1.names
  seen : t.1.seen = b.2.1.seen
  made : t.1.made = b.2.1.made
  table : t.2 = joined H T b
variable {C Qa Qs Qr} {ν : (z : Z) → PMF (V z)} {K : Keys Γ} {H : Bytes → Option Out} {T : Tab V}
theorem law_old (y : Old Γ Z) (t : Tab (Old.Ans V)) :
    lawWith (ro (Old.law ν)) (old y) t = ((t y).elim (y.law ν) .pure).map fun v => (v, put t y v) := (lawWith_call ..).trans (ro_eq ..)
theorem cp_old (y : Old Γ Z) {t : Tab (Old.Ans V)} {P : α → β × Tab (Old.Ans V) → Prop} {f : y.Ans V → β} {g : y.Ans V → α}
    {μ : PMF (y.Ans V)} (h : ∀ v, P (g v) (f v, put t y v)) (e : μ = (t y).elim (y.law ν) .pure := by rfl) :
    Cp P (μ.map g) (lawWith (ro (Old.law ν)) (f <$> old y) t) := by
  rw [e, lawWith_map, law_old, PMF.map_comp]; exact Cp.maps _ fun v _ => h v
theorem put_of {t t' : Tab (Old.Ans (Γ := Γ) V)} {y v} (e : t' y = some v) (n : ∀ x ≠ y, t' x = t x) : put t y v = t' := by
  funext x; by_cases c : x = y
  · subst c; rw [put_self, e]
  · rw [put_ne c, n x c]
theorem put_ora (b : BaseSt Γ) (z v) : put (joined H T b) (.ora z) v = joined H T ({ b.1 with ora := put b.1.ora z v }, b.2) :=
  put_of (put_self ..) fun x n => by cases x <;> first | rfl | exact put_ne fun e => n (by rw [e])
theorem put_pub (b : BaseSt Γ) (z v) : put (joined H T b) (.pub z) v = joined H T ({ b.1 with pub := put b.1.pub z v }, b.2) :=
  put_of (put_self ..) fun x n => by cases x <;> first | rfl | exact put_ne fun e => n (by rw [e])
theorem put_com (b : BaseSt Γ) (z v) {s : SecSt Γ} (e : s.table = put (V := fun _ => Dig) b.2.1.table z v) :
    put (joined H T b) (.com z) v = joined H T (b.1, s, b.2.2) :=
  put_of (by simp only [joined, e, put_self]) fun x n => by cases x <;> first | rfl | exact (congrFun e _).trans (put_ne fun e => n (by rw [e]))
theorem put_toss (b : BaseSt Γ) (z v f) : put (joined H T b) (.toss z) v = joined H T (b.1, b.2.1, { b.2.2 with table := put b.2.2.table z v, total := f }) :=
  put_of (put_self ..) fun x n => by cases x <;> first | rfl | exact put_ne fun e => n (by rw [e])
theorem put_hash (b : BaseSt Γ) (z v) : put (joined H T b) (.hash z) v = joined (put (V := fun _ => Out) H z v) T b :=
  put_of (put_self (V := fun _ => Out) ..) fun x n => by cases x <;> first | rfl | exact put_ne (V := fun _ => Out) fun e => n (by rw [e])
theorem put_own (b : BaseSt Γ) (z v) : put (joined H T b) (.own z) v = joined H (put T z v) b :=
  put_of (put_self ..) fun x n => by cases x <;> first | rfl | exact put_ne fun e => n (by rw [e])
theorem law_cell {Q σ : Type} {R : Q → Type} (h : Host Q R σ) (N : Hybrid.Name Γ → Option B32) (a) (t : σ) :
    lawWith h (cell N a (sample (Common.unif B32))) t = (ro (V := fun _ => B32) (fun _ => Common.unif B32) a N).map (·, t) := by
  unfold cell
  rcases e : N a with _ | v
  · rw [ro_none _ e, PMF.map_comp]; simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; congr!
  · rw [ro_some _ e, PMF.pure_map]; rfl
theorem sim_base (x) {b t} (h : Fit K H T b t) : Paired (base C false false) (under (ro (Old.law ν)) (desk C K)) (call x) b (call x) t
    fun a b a' t => a = a' ∧ Fit K H T b t := by
  obtain ⟨s, _⟩ := t; obtain ⟨rfl, ts, nm, sn, md, rfl⟩ := h
  dsimp only at nm sn md
  have ora (z) : Cp (fun a a' => a.1 = a'.1.1 ∧ Fit b.1.K H T a.2 (a'.1.2, a'.2)) ((b.1.readOra z).map fun r => (r.1, r.2, b.2))
      (lawWith (ro (Old.law ν)) ((·, s) <$> old (.ora z)) (joined H T b)) := by
    simp only [Hybrid.KeySt.readOra, ro_eq, PMF.map_comp]
    exact cp_old (.ora z) fun v => ⟨rfl, rfl, ts, nm, sn, md, put_ora ..⟩
  have pub (z) : Cp (fun a a' => a.1 = a'.1.1 ∧ Fit b.1.K H T a.2 (a'.1.2, a'.2)) ((b.1.readPub z).map fun r => (r.1, r.2, b.2))
      (lawWith (ro (Old.law ν)) ((·, s) <$> old (.pub z)) (joined H T b)) := by
    simp only [Hybrid.KeySt.readPub, ro_eq, PMF.map_comp]
    exact cp_old (.pub z) fun v => ⟨rfl, rfl, ts, nm, sn, md, put_pub ..⟩
  have same {δ : Type} (v : δ) : Cp (fun a a' => a.1 = a'.1.1 ∧ Fit b.1.K H T a.2 (a'.1.2, a'.2)) ((PMF.pure (v, b.1)).map fun r => (r.1, r.2, b.2))
      (lawWith (ro (Old.law ν)) (pure (v, s) : On V Γ _) (joined H T b)) := by
    rw [PMF.pure_map]; exact Cp.pure ⟨rfl, rfl, ts, nm, sn, md, rfl⟩
  have pad (x) : Cp (fun a a' => a.1 = a'.1.1 ∧ Fit b.1.K H T a.2 (a'.1.2, a'.2)) ((Hybrid.padHost C false x b.1).map fun r => (r.1, r.2, b.2))
      (lawWith (ro (Old.law ν)) ((·, s) <$> padded b.1.K x) (joined H T b)) := by
    simp only [Hybrid.padHost, padded, Bool.false_eq_true, false_and, if_false]
    split; exacts [same _, pub (.pads ..)]
  refine .under_right ?_
  unfold Hybrid.Lay.Sim; rw [lawWith_call]
  rcases x with x | x | x | x
  · exact pad x
  · cases x <;> simp only [base, Hybrid.keyHost, desk, Bool.false_eq_true, false_and, if_false]
    · exact ora _
    · exact pub _
    · exact same _
    · split; exacts [same _, ora (.mask ..)]
    · split; exacts [same _, pub (.checkPad ..)]
    · split; exacts [pad _, same _]
  · cases x with
    | ask z =>
      simp only [base, Hybrid.secHost, desk, ro_eq, PMF.map_comp, sn]
      exact cp_old (.com z) fun v => ⟨rfl, rfl, ts, nm, rfl, md, put_com _ _ _ rfl⟩
    | make h x =>
      simp only [base, Hybrid.secHost, desk, lawWith_seq, law_cell, nm, md, PMF.map_bind, PMF.bind_map]
      refine Cp.draw _ fun a _ => ?_
      simp only [ro_eq, PMF.map_comp]
      exact cp_old (.com (h, x, a.1)) fun v => ⟨rfl, rfl, ts, rfl, sn, rfl, put_com _ _ _ rfl⟩
    | «show» h =>
      simp only [base, Hybrid.secHost, desk, lawWith_map, law_cell, nm, sn, md, PMF.map_comp]
      exact Cp.maps _ fun v _ => ⟨rfl, rfl, ts, rfl, rfl, rfl, rfl⟩
    | seen => simp only [base, Hybrid.secHost, desk, PMF.pure_map]; exact Cp.pure ⟨sn.symm, rfl, ts, nm, sn, md, rfl⟩
  · cases x with
    | ask z =>
      obtain ⟨f, e⟩ : ∃ f : z.Ans → Prop, Hybrid.tossHost false (.ask z) b.2.2 = ((b.2.2.table z).elim z.law .pure).map fun v =>
          (v, { b.2.2 with table := put b.2.2.table z v, total := f v }) := by
        cases z <;> simp only [Hybrid.tossHost, ts, Hybrid.TossSt.read, ro_eq, PMF.map_comp] <;> exact ⟨_, rfl⟩
      simp only [base, desk, e, PMF.map_comp]
      exact cp_old (.toss z) fun v => ⟨rfl, rfl, ts, nm, sn, md, put_toss ..⟩
    | fix => simp only [base, Hybrid.tossHost, desk, Bool.false_eq_true, false_and, if_false, PMF.pure_map]; exact Cp.pure ⟨trivial, rfl, ts, nm, sn, md, rfl⟩
    | ready => simp only [base, Hybrid.tossHost, desk, Bool.false_eq_true, if_false, PMF.pure_map]; exact Cp.pure ⟨trivial, rfl, ts, nm, sn, md, rfl⟩
/-- The states of the layers against the kept states and the one table. -/
def Held (K : Keys Γ) (T : Tab V) (w : TopSt Γ) (t : Kept Γ × Tab (Old.Ans (Γ := Γ) V)) : Prop :=
  w.2.1 = t.1.1 ∧ w.2.2.1 = t.1.2.1 ∧ Fit K w.1 T w.2.2.2 (t.1.2.2, t.2)
theorem sim_top (x) {w t} (h : Held K T w t) : Paired (Hybrid.Lay.top C Qa Qr) (under (ro (Old.law ν)) (layers C Qa Qr K)) (call x) w (call x) t
    fun a w a' t => a = a' ∧ Held K T w t := by
  obtain ⟨H, u, c, b⟩ := w; obtain ⟨⟨_, _, s⟩, t⟩ := t; obtain ⟨rfl, rfl, h⟩ := h
  refine .under_right ?_
  rcases x with x | y
  · refine Hybrid.Lay.Sim.congr_left (h := Hybrid.Lay.top C Qa Qr) (p' := Hybrid.mid x) rfl ?_
    unfold Hybrid.Lay.Sim; rw [Hybrid.Lay.top_mid]
    refine Cp.map_left ?_
    change Paired (Hybrid.Lay.low C) (ro (Old.law ν)) (upper C Qa Qr x u) (c, b) (layers C Qa Qr K (.inl x) (u, c, s)) t
      fun a s r t => a.1 = r.1 ∧ Held K T (H, a.2, s) (r.2, t)
    refine .map_right (.serve_right (.serve_right ?_))
    exact (Hybrid.Lay.Sim.run (Inv := fun s t => s.1 = t.1 ∧ Fit K H T s.2 t.2) (fun x s t _ i => .under_left (.under_right (by
      obtain ⟨c, b⟩ := s; obtain ⟨_, t⟩ := t; obtain ⟨rfl, i⟩ := i
      exact (Hybrid.Lay.Sim.run (fun x s t _ i => sim_base x i) (.all _) i).mono fun _ _ _ _ e => ⟨by rw [e.1], by rw [e.1], e.2.2⟩)))
      (.all _) ⟨rfl, h⟩).mono fun _ _ _ _ e => ⟨by rw [e.1], by rw [e.1], e.2.2.1, e.2.2.2⟩
  · obtain ⟨k, ts, nm, sn, md, rfl⟩ := h
    refine .of_laws (Hybrid.Lay.top_hash y _) rfl ?_
    exact cp_old (.hash y) fun v => ⟨rfl, rfl, rfl, k, ts, nm, sn, md, put_hash ..⟩
/-- The game of the layers is the code on one family of oracles. -/
theorem sim_laid (A : _ → Prog (Move (scheme₂ Γ) ⊕ Z) (Two Move.Reply V) (Forgery (types Γ))) (u : Setup Γ) :
    Paired (Hybrid.Lay.top C Qa Qr) (ro (Old.law ν)) (Hybrid.playing C Qa Qs Qr (fun x => aside ν (A x)) u.1 u.2.1) (fun _ => none, {}, {}, { K := u.2.2 }, {}, {})
      (laidRun C Qa Qs Qr u (A (handed C u))) (fun _ => none) fun a _ b _ => a = b := by
  refine .left_pure (Hybrid.Lay.law_each_pure fun i => Hybrid.Lay.law_each_pure fun l => Hybrid.Lay.top_key i l _) ?_
  have : (fun i => if i ∈ C then some ((u.key, {}, { key := u.2.1.heldBy i, pair := fun l => if i ∈ C ∨ l ∈ C then Hybrid.Lay.pairs u.2.2 i l else 0 }),
      fun _ => none) else none : Party Γ.ρ → Option (State₂ Γ)) = (handed C u).2 := by
    funext i; simp only [handed]; split_ifs with c
    · simp only [c, true_or, if_true]; rfl
    · rfl
  refine .seq (P := fun a w b t => a.1 = b.1 ∧ a.2 = b.2.1 ∧ ∃ T, Held u.2.2 T w (b.2.2, t)) (.serve_left (.map_left (.serve_left (.serve_right ?_)))) ?_
  · refine this ▸ (Hybrid.Lay.Sim.run (Inv := fun s t => s.2.1 = t.1.1 ∧ Held u.2.2 s.1 s.2.2 (t.1.2, t.2)) (fun x s t _ i => ?_) (.all _)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by funext y; cases y <;> rfl⟩).mono fun _ _ _ _ e => ⟨e.1, e.2.2.1, _, e.2.2.2⟩
    obtain ⟨T, g, w⟩ := s; obtain ⟨⟨_, k⟩, t⟩ := t; obtain ⟨rfl, i⟩ := i
    refine .under_left (.under_right ?_)
    rcases x with x | z
    · refine .map (.under_left (.serve_right ?_))
      exact (Hybrid.Lay.Sim.run (fun x s t _ i => sim_top x i) (.all _) i).mono fun _ _ _ _ e => ⟨by rw [e.1], by rw [e.1], e.2.2⟩
    · obtain ⟨e, e', k, ts, nm, sn, md, rfl⟩ := i
      refine .of_laws (μ := ((T z).elim (ν z) .pure).map fun v => ((v, put T z v), g, w)) ?_ rfl
        (cp_old (.own z) fun v => ⟨rfl, rfl, e, e', k, ts, nm, sn, md, put_own ..⟩)
      simp only [keeps]
      rcases e : T z with _ | v
      · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · simp only [lawWith_pure, PMF.pure_map, Option.elim_some, Hybrid.Lay.put_eq e]
  · rintro ⟨f, g⟩ w ⟨_, _, k⟩ t ⟨rfl, rfl, T, i⟩
    exact .map_right (.serve_right ((Hybrid.Lay.Sim.run (fun x s t _ i => sim_top x i) (.all _) i).mono fun _ _ _ _ e => e.1))

end Glaze.Game.Quantum.Pool.Laying
