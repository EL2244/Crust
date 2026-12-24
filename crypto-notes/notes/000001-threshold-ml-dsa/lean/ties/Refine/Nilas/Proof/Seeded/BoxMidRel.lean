import Refine.Nilas.Proof.Seeded.BoxMid
/-! # The two composite games, their steps, and the relation between their states -/
noncomputable section
namespace Refine.Nilas.Seeded.Mid
open Aeneas Aeneas.Std Result Common Common.Hop Rust nilas Classical Function Refine.Nilas.Code
open Rime.Keygen.Shown (any tableHost tabled)
variable (weak : Bool) (K : ℕ)

abbrev ZL := Cell ⊕ Keyed.Cell Dig (Fin K) Bytes
abbrev VL : ZL K → Type := Two Cell.Ans (Keyed.Cell.Ans Y1)
abbrev Shown := List (Fin K × Dig)
def leftHost (x : Ask) (s : Desk × Shown K) : Prog (ZL K) (VL K) (x.Reply × Desk × Shown K) :=
  Law.nest (host1 weak K) (Hop.under Cell.Ans (tableHost (N := Dig) (H := Fin K) (X := Bytes) (Y := Y1))) x s
abbrev lawL : (z : ZL K) → PMF (VL K z) := laws Cell.law (Keyed.Cell.law law1)
def leftGame : Game Unit Ask.Reply Bool := Game.on (lawL K) (pure ((), ⟨[], [], []⟩, [])) (leftHost weak K) fun b _ => pure b
theorem left_eq (B : Caller Ask.Reply) :
    (tabled (N := Dig) (H := Fin K) law1).chance ((L1 weak K).run B) = (leftGame weak K).chance B := by
  rw [tabled, Hop.box, comp_on, leftGame]
  congr 2
  funext a s; cases a <;> simp [L1, second] <;> rfl
abbrev ZR := Cell2 ⊕ Keyed.Cell Dig (Fin K) (Option Bytes)
abbrev VR : ZR K → Type := Two Cell2.Ans (Keyed.Cell.Ans Y2)
def earlyHost : (c : KC2 K) → Unit → Prog (Keyed.Cell Dig (Fin K) (Option Bytes)) (Keyed.Cell.Ans Y2) (KR2 K c × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
def rightHost (x : Ask) (s : Desk2 K × Unit) : Prog (ZR K) (VR K) (x.Reply × Desk2 K × Unit) :=
  Law.nest (host2 weak K) (Hop.under Cell2.Ans (earlyHost K)) x s
abbrev lawR : (z : ZR K) → PMF (VR K z) := laws Cell2.law (Keyed.Cell.law law2)
def rightGame : Game Unit Ask.Reply Bool :=
  Game.on (lawR K) (pure ((), ⟨⟨[], [], []⟩, [], []⟩, ())) (rightHost weak K) fun b _ => pure b
theorem right_eq (B : Caller Ask.Reply) : (Keyed.early any law2).chance ((L2 weak K).run B) = (rightGame weak K).chance B := by
  rw [Keyed.early, Hop.box, comp_on, rightGame]
  congr 2
  · funext x s; unfold rightHost; congr 2; funext c t; cases c <;> rfl
  · funext a s; cases a <;> simp [L2, second] <;> rfl

/-! ## The steps, written out -/
variable {weak K} {d : Desk} {l : Shown K} {e : Desk2 K}
theorem left_spot {b : Bool} {z : Bytes} (h : ¬ (¬ b ∧ Long (place weak false) z)) :
    leftHost weak K (.ask (b, z)) (d, l) = .ask (.inl (.inl (b, z))) fun y => .ret (y, d, l) := by
  unfold leftHost Law.nest; rw [host1, if_neg h]; rfl
theorem left_long {z : Bytes} (h : Long (place weak false) z) : leftHost weak K (.ask (false, z)) (d, l) =
    match l.find? (·.2 = (split (place weak false) z).1) with
    | some p => .ask (.inr (.own p.1 (split (place weak false) z).2)) fun y => .ret (y, d, l)
    | none => .ask (.inr (.base (split (place weak false) z).1 (split (place weak false) z).2)) fun y => .ret (y, d, l) := by
  unfold leftHost Law.nest; rw [host1, if_pos ⟨nofun, h⟩]
  show _ <$> Prog.bind (second (tableHost (.ask _ _) l)) _ = _
  have fe : ∀ n : Dig, l.find? (fun p => @decide (p.2 = n) (propDecidable _)) = l.find? (·.2 = n) := fun n => by
    congr; funext p; congr
  rw [tableHost, fe]
  cases l.find? (·.2 = (split (place weak false) z).1) <;> rfl
theorem left_share {h : ℕ} {r : Bytes} (v : d.Share weak K h r) : leftHost weak K (.share h r) (d, l) =
    .ask (.inr (.own ⟨h, v.2.1⟩ r)) fun D => .draw (unif Dig) fun n =>
      .ret (patch D n, { d with shares := d.shares ++ [(h, r, D)] }, l) := by
  unfold leftHost Law.nest; rw [host1, dif_pos v]; rfl
theorem left_nonce {ℓ : ℕ} {r : Bytes} (v : d.Nonce ℓ r) : leftHost weak K (.nonce ℓ r) (d, l) =
    .ask (.inl (.inl (true, put 64 (hedgeOf (d.bytes ℓ)) r))) fun D => .ret (D, { d with nonces := (ℓ, r, D) :: d.nonces }, l) := by
  unfold leftHost Law.nest; rw [host1, if_pos v]; rfl
theorem left_show {h : ℕ} (v : h < K) : leftHost weak K (.show h) (d, l) = .ask (.inr (.name ⟨h, v⟩)) fun n =>
    .ret ((n, fun ℓ => if d.Under h ℓ then hedgeOf (d.bytes ℓ) else 0), { d with shown := h :: d.shown },
      if (⟨h, v⟩ : Fin K) ∈ l.map (·.1) then l else l ++ [(⟨h, v⟩, n)]) := by
  unfold leftHost Law.nest; rw [host1, dif_pos v]
  refine congrArg (Prog.ask _) (funext fun n => ?_)
  show Prog.ret (_, _, @ite _ _ (_) _ _) = _
  congr
theorem right_spot {b : Bool} {z : Bytes} (h : ¬ Long (if b then 64 else place weak false) z) :
    rightHost weak K (.ask (b, z)) (e, ()) = .ask (.inl (.spot (b, z))) fun y => .ret (y, e, ()) := by
  unfold rightHost Law.nest
  cases b
  · rw [host2]; dsimp only; rw [if_neg (show ¬ Long (place weak false) z from h)]; rfl
  · rw [host2, if_neg (show ¬ Long 64 z from h)]; rfl
theorem right_nonceAsk {z : Bytes} (h : Long 64 z) : rightHost weak K (.ask (true, z)) (e, ()) =
    .ask (.inr (.base (split 64 z).1 (some (split 64 z).2))) fun y => .ret (y, e, ()) := by
  unfold rightHost Law.nest; rw [host2, if_pos h]; rfl
theorem right_long {z : Bytes} (h : Long (place weak false) z) : rightHost weak K (.ask (false, z)) (e, ()) =
    match e.names.find? (·.2 = (split (place weak false) z).1) with
    | some p => match e.desk.runAt p.1.val (split (place weak false) z).2 with
      | some (ℓ, body) => .ret (patch body (nameOf e.hedges ℓ), e, ())
      | none => .ask (.inl (.own1 p.1.val (split (place weak false) z).2)) fun y => .ret (y, e, ())
    | none => .ask (.inl (.base1 (split (place weak false) z).1 (split (place weak false) z).2)) fun y => .ret (y, e, ()) := by
  unfold rightHost Law.nest; rw [host2]; dsimp only; rw [if_pos h]
  cases e.names.find? (·.2 = (split (place weak false) z).1) with
  | none => rfl
  | some p => dsimp only; rcases e.desk.runAt p.1.val (split (place weak false) z).2 with _ | ⟨ℓ, body⟩ <;> rfl
theorem right_share {h : ℕ} {r : Bytes} (v : e.desk.Share weak K h r) : rightHost weak K (.share h r) (e, ()) =
    .ask (.inl (.body h r)) fun body => .ask (.inr (.name ⟨e.desk.shares.length, v.1⟩)) fun m => .ask (.inr (.base m none)) fun _ =>
      .draw (unif Dig) fun n => .ret (patch body n, { e with desk := { e.desk with shares := e.desk.shares ++ [(h, r, body)] } }, ()) := by
  unfold rightHost Law.nest; rw [host2, if_pos v, dif_pos v.1]; rfl
theorem right_nonce {ℓ : ℕ} {r : Bytes} (v : e.desk.Nonce ℓ r) (hℓ : ℓ < K) : rightHost weak K (.nonce ℓ r) (e, ()) =
    .ask (.inr (.name ⟨ℓ, hℓ⟩)) fun m => .ask (.inr (.base m (some r))) fun D =>
      .ret (D, { e with desk := { e.desk with nonces := (ℓ, r, D) :: e.desk.nonces } }, ()) := by
  unfold rightHost Law.nest; rw [host2, if_pos v, dif_pos hℓ]; rfl
theorem showAll_run {α β : Type} {U : Tab (VR K)} {g : ℕ → Dig} (f : α × Unit → β) (k : List (ℕ × Dig) → Over2 K α) (ls : List ℕ)
    (h : ∀ ℓ ∈ ls, ∃ hℓ : ℓ < K, U (.inr (.name ⟨ℓ, hℓ⟩)) = some (g ℓ)) (m : List (ℕ × Dig)) :
    lazyT (lawR K) (f <$> (showAll K ls m >>= k).serve (Hop.under Cell2.Ans (earlyHost K)) ()) U =
      lazyT (lawR K) (f <$> (k (m ++ ls.map fun ℓ => (ℓ, g ℓ))).serve (Hop.under Cell2.Ans (earlyHost K)) ()) U := by
  induction ls generalizing m with
  | nil => rw [List.map_nil, List.append_nil]; rfl
  | cons ℓ ls ih =>
    obtain ⟨hℓ, c⟩ := h ℓ List.mem_cons_self
    rw [showAll, dif_pos hℓ]
    show lazyT _ (.ask (.inr (.name ⟨ℓ, hℓ⟩)) fun n =>
      f <$> (showAll K ls (m ++ [(ℓ, n)]) >>= k).serve (Hop.under Cell2.Ans (earlyHost K)) ()) U = _
    rw [lazyT_ask_some _ c, ih fun j hj => h j (List.mem_cons_of_mem _ hj), List.map_cons, List.append_assoc]; rfl
theorem right_show {h : ℕ} (v : h < K) : rightHost weak K (.show h) (e, ()) = .ask (.inl (.name1 h)) fun n =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (showAll K ((List.range e.desk.shares.length).filter (e.desk.Under h ·)) e.hedges >>= fun m =>
      pure (((n, fun ℓ => if e.desk.Under h ℓ then nameOf m ℓ else 0), ⟨{ e.desk with shown := h :: e.desk.shown },
        if (⟨h, v⟩ : Fin K) ∈ e.names.map (·.1) then e.names else e.names ++ [(⟨h, v⟩, n)], m⟩) :
          (Dig × (ℕ → Dig)) × Desk2 K)).serve (Hop.under Cell2.Ans (earlyHost K)) () := by
  unfold rightHost Law.nest; rw [host2, dif_pos v]; rfl

/-! ## The relation -/
structure Tied (d : Desk) (l : Shown K) (T : Tab (VL K)) (e : Desk2 K) (U : Tab (VR K)) : Prop where
  places : places d = places e.desk
  nonces : d.nonces = e.desk.nonces
  shown : d.shown = e.desk.shown
  names : l = e.names
  bound : d.shares.length ≤ K
  seen : ∀ p ∈ l, p.1.val ∈ d.shown
  hedges : ∀ x ∈ e.hedges, x.1 < d.shares.length ∧ x.2 = hedgeOf (d.bytes x.1)
  known : ∀ p ∈ l, ∀ ℓ, d.Under p.1.val ℓ → ℓ ∈ e.hedges.map (·.1)
  hedge : ∀ ℓ : Fin K, ℓ.val < d.shares.length → ∃ n, U (.inr (.name ℓ)) = some n ∧ d.bytes ℓ = patch (e.desk.bytes ℓ) n
  unread : ∀ ℓ : Fin K, d.shares.length ≤ ℓ.val → U (.inr (.name ℓ)) = none
  body : ∀ h r, d.runAt h r = none → U (.inl (.body h r)) = none
  fresh : ∀ h x, h ∉ d.shown → U (.inl (.own1 h x)) = none
  held : ∀ (h : Fin K) x ℓ D, d.runAt h.val x = some (ℓ, D) → T (.inr (.own h x)) = some D
  own : ∀ (h : Fin K) x, d.runAt h.val x = none → U (.inl (.own1 h.val x)) = T (.inr (.own h x))
  short : ∀ b z, ¬ (b = true ∧ Long 64 z) → U (.inl (.spot (b, z))) = T (.inl (.inl (b, z)))
  long : ∀ z, Long 64 z → U (.inr (.base (split 64 z).1 (some (split 64 z).2))) = T (.inl (.inl (true, z)))
  base : ∀ n x, U (.inl (.base1 n x)) = T (.inr (.base n x))
  first : ∀ h : Fin K, U (.inl (.name1 h.val)) = T (.inr (.name h))
/-- A read of two cells that stand for each other keeps the relation. -/
theorem Tied.read {T T' : Tab (VL K)} {U U' : Tab (VR K)} (m : Tied d l T e U) {c c'} (o : Off T T' c) (o' : Off U U' c')
    (h1 : ∀ ℓ, .inr (.name ℓ) ≠ c') (h2 : ∀ h r, .inl (.body h r) ≠ c') (h3 : ∀ h x, .inl (.own1 h x) = c' → h ∈ d.shown)
    (h4 : ∀ (h : Fin K) x, .inr (.own h x) = c → d.runAt h.val x = none)
    (own : ∀ (h : Fin K) x, .inl (.own1 h.val x) = c' ∨ .inr (.own h x) = c → U' (.inl (.own1 h.val x)) = T' (.inr (.own h x)))
    (short : ∀ b z, ¬ (b = true ∧ Long 64 z) → .inl (.spot (b, z)) = c' ∨ .inl (.inl (b, z)) = c →
      U' (.inl (.spot (b, z))) = T' (.inl (.inl (b, z))))
    (long : ∀ z, Long 64 z → .inr (.base (split 64 z).1 (some (split 64 z).2)) = c' ∨ .inl (.inl (true, z)) = c →
      U' (.inr (.base (split 64 z).1 (some (split 64 z).2))) = T' (.inl (.inl (true, z))))
    (base : ∀ n x, .inl (.base1 n x) = c' ∨ .inr (.base n x) = c → U' (.inl (.base1 n x)) = T' (.inr (.base n x)))
    (first : ∀ h : Fin K, .inl (.name1 h.val) = c' ∨ .inr (.name h) = c → U' (.inl (.name1 h.val)) = T' (.inr (.name h))) :
    Tied d l T' e U' :=
  { m with
    hedge := fun ℓ h => (o' _ (h1 ℓ)).symm ▸ m.hedge ℓ h
    unread := fun ℓ h => (o' _ (h1 ℓ)).trans (m.unread ℓ h)
    body := fun h r n => (o' _ (h2 h r)).trans (m.body h r n)
    fresh := fun h x n => (o' _ fun c => n (h3 h x c)).trans (m.fresh h x n)
    held := fun h x ℓ D n => (o _ fun c => by rw [h4 h x c] at n; cases n).trans (m.held h x ℓ D n)
    own := fun h x n => byContradiction fun u => by
      have := not_or.1 (mt (own h x) u); exact u ((o' _ this.1).trans ((m.own h x n).trans (o _ this.2).symm))
    short := fun b z n => byContradiction fun u => by
      have := not_or.1 (mt (short b z n) u); exact u ((o' _ this.1).trans ((m.short b z n).trans (o _ this.2).symm))
    long := fun z n => byContradiction fun u => by
      have := not_or.1 (mt (long z n) u); exact u ((o' _ this.1).trans ((m.long z n).trans (o _ this.2).symm))
    base := fun n x => byContradiction fun u => by
      have := not_or.1 (mt (base n x) u); exact u ((o' _ this.1).trans ((m.base n x).trans (o _ this.2).symm))
    first := fun h => byContradiction fun u => by
      have := not_or.1 (mt (first h) u); exact u ((o' _ this.1).trans ((m.first h).trans (o _ this.2).symm)) }
variable {T T' : Tab (VL K)} {U U' : Tab (VR K)}
theorem Tied.readLong (m : Tied d l T e U) {z : Bytes} (hz : Long 64 z) (o : Off T T' (.inl (.inl (true, z))))
    (o' : Off U U' (.inr (.base (split 64 z).1 (some (split 64 z).2))))
    (v : U' (.inr (.base (split 64 z).1 (some (split 64 z).2))) = T' (.inl (.inl (true, z)))) : Tied d l T' e U' := by
  refine m.read o o' nofun nofun nofun nofun (by rintro _ _ (c | c) <;> cases c) ?_ ?_ (by rintro _ _ (c | c) <;> cases c)
    (by rintro _ (c | c) <;> cases c)
  · rintro b z' n (c | c) <;> cases c; exact absurd ⟨rfl, hz⟩ n
  · rintro z' n (c | c)
    · have c := Keyed.Cell.base.inj (Sum.inr.inj c)
      obtain rfl := split_inj n hz (Prod.ext c.1 (Option.some.inj c.2)); exact v
    · cases c; exact v
end Refine.Nilas.Seeded.Mid
