import Common.Hops.Main
import Graupel.Adaptive.Whole.Proof.SignLabel
import Graupel.Adaptive.Whole.Proof.SignLock
open Common.Hop
/-! # Graupel under adaptive corruption: the unlock strings as hidden names -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Games Graupel.Proof.Sign
open Graupel.Proof.Sign.Boxed (read_via reading_via fresh_via arm_via written_via)
open Graupel.Proof.Sign.Table (routed via_code via_forges)
open Graupel.Lock (Stage with_map with_call with_via with_bind with_sample with_pure fixed_told)
open Common (Game Layer onBelow)
open scoped ENNReal

/-! ## A finite class of points, drawn at the start -/
section
variable {Z F Y β : Type} {V : Z → Type}
/-- Answers the points of F by K. -/
def fill (K : F → Y) : (c : Z ⊕ F) → Prog Z V (Two V (fun _ => Y) c) | .inl z => call z | .inr f => pure (K f)
theorem upfront [Fintype F] [Fintype Y] [Nonempty Y] (ν : (z : Z) → PMF (V z)) (p : Prog (Z ⊕ F) (Two V fun _ => Y) β) :
    ∀ (T : Tab (Two V fun _ : F => Y)) (T' : Tab V), (∀ z, T (.inl z) = T' z) → lazy (laws ν fun _ => unif Y) p T =
      (unif (F → Y)).bind fun K => lazy ν (p.via (fill fun f => (T (.inr f)).getD (K f))) T' := by
  induction p with
  | ret a => exact fun _ _ _ => (PMF.bind_const ..).symm
  | draw q k ih => exact fun T T' h => (congrArg q.bind (funext fun b => ih b T T' h)).trans (PMF.bind_comm ..)
  | ask c k ih =>
    intro T T' h
    rcases c with z | f
    · show _ = PMF.bind _ fun K => lazy ν (.ask z fun v => (k v).via _) T'
      cases o : T' z with
      | some v => simp only [lazy_ask_some _ o, lazy_ask_some _ ((h z).trans o)]; exact ih v T T' h
      | none =>
        simp only [lazy_ask_none _ o, lazy_ask_none _ ((h z).trans o)]
        rw [PMF.bind_comm]
        refine congrArg (ν z).bind (funext fun v => (ih v _ (update T' z (some v)) fun y => ?_).trans ?_)
        · by_cases e : y = z
          · subst e; exact (@update_self _ _ (_) ..).trans (update_self (β := fun z => Option (V z)) ..).symm
          · exact (@update_of_ne _ _ (_) _ _ (by simpa using e) ..).trans ((h y).trans (update_of_ne e ..).symm)
        · exact congrArg (PMF.bind _) (funext fun K => congrArg (fun K => lazy ν ((k v).via (fill K)) _) (funext fun f =>
            congrArg (Option.getD · (K f)) (@update_of_ne _ _ (_) _ _ (by simp) ..)))
    · show _ = PMF.bind _ fun K : F → Y => lazy ν ((k ((T (.inr f)).getD (K f))).via _) T'
      cases o : T (.inr f) with
      | some y => rw [lazy_ask_some _ o]; exact ih y T T' h
      | none =>
        rw [lazy_ask_none _ o, ← Reprogram.unif_update f]
        refine congrArg (unif Y).bind (funext fun y => (ih y _ T' fun z => (@update_of_ne _ _ (_) _ _ (by simp) ..).trans (h z)).trans
          (congrArg (PMF.bind _) (funext fun K => ?_)))
        simp only [Option.getD_none, update_self]
        refine congrArg (fun K => lazy ν ((k y).via (fill K)) T') (funext fun g => ?_)
        by_cases e : g = f
        · subst e; rw [@update_self _ _ (_), o, update_self]; rfl
        · rw [@update_of_ne _ _ (_) _ _ (by simpa using e), update_of_ne e]
end

/-! ## The layer over hidden names -/
/-- A string is named by its attempt and party. -/
abbrev Handle := Name × Party
/-- The oracles of Inner apart from the masks. -/
abbrev Rest := Bytes ⊕ (_ : Name × Seed) × LockTag
abbrev Rest.Ans : Rest → Type := Two (fun _ => Out) fun _ => LockMatrix
def Rest.dist : (z : Rest) → PMF z.Ans := laws (fun _ => unif Out) fun _ => unif LockMatrix
abbrev Named := Keyed.Call (H := Handle) (X := Handle) Key Eq
abbrev Named.Reply : Named → Type := Keyed.Call.Reply (N := Key) (fun _ : Handle => Fine) Eq
abbrev Over := Prog (Named ⊕ Rest) (Two Named.Reply Rest.Ans)
/-- The oracles of Inner with no mask. -/
def side : (z : Inner) → Over z.Ans
  | .inl (.h y) => call (Sum.inr (Sum.inl y))
  | .inl (.hide ..) => pure 0
  | .inr c => call (Sum.inr (Sum.inr c))
def showing (h : Handle) : Over Key := call (Sum.inl (Keyed.Call.show h))
def masking (h : Handle) : Over Fine := call (Sum.inl (Keyed.Call.eval h h rfl))
/-- Shows the strings of the parties in l. -/
def showAll (τ : Name) (l : List Party) (sd : Party → Key) : Over (Party → Key) :=
  l.foldlM (fun sd j => update sd j <$> showing (τ, j)) sd
/-- The strings after the lock is given. -/
def Strings.lock (s : Strings) (τ : Name) (o : Prop) : Strings := { s with
  locked := update s.locked τ true
  record := if o then { s.record with freed := s.record.mu τ :: s.record.freed } else s.record }
variable (C : Caps) (E : Engine) (rel : Bool)
/-- Real errors at all places. -/
def noise (l' : Fin P4) : PMF (Centres C) := Centre.masked (Sign.setup C E) (whole l') 0
set_option maxRecDepth 4000 in
/-- The last round with no string in the state. -/
def keyed (stage : Name → Stage (Vec 5 Fq)) : (x : Round) → Strings → Over (x.Reply C × Strings)
  | .seal τ H, s => match stage τ, s.sealed τ with
    | .ready _ _ z, none => if H.Nonempty then
        (fun m => (some (raised z + ∑ j, m j), { s with sealed := update s.sealed τ (some (H, 0)) })) <$>
          each 128 fun j => if j ∈ H then masking (τ, j) else pure 0
      else pure (none, s)
    | _, _ => pure (none, s)
  | .string τ j, s => match s.sealed τ with
    | some (H, _) => if j ∈ H ∧ ∃ k ∈ H.erase j, k ∉ s.shown τ then
        (fun n => (some n, { s with shown := update s.shown τ (insert j (s.shown τ)) })) <$> showing (τ, j) else pure (none, s)
    | none => pure (none, s)
  | .lock τ l' S H', s => match stage τ, s.sealed τ with
    | .ready n a z, some (H, _) => if ¬ s.locked τ ∧ H' ⊆ H then (fun Y => (some Y, s.lock τ (Opens (n, a, z) l'))) <$>
        if Opens (n, a, z) l' then showAll τ H'.sort 0 >>= fun sd =>
          (fun Y : Centres C => (Y + encoded C S H' sd : Centres C)) <$> sample (noise C E l')
        else sample (unif (Centres C))
      else pure (none, s)
    | _, _ => pure (none, s)
section
variable {C} {stage : Name → Stage (Vec 5 Fq)} {s : Strings} {τ : Name} {H H' S : Finset Party} {c a z sd l'}
/-- The call seal is answered. -/
def Seals (stage : Name → Stage (Vec 5 Fq)) (s : Strings) (τ : Name) (H : Finset Party) : Prop :=
  (∃ c a z, stage τ = .ready c a z) ∧ s.sealed τ = none ∧ H.Nonempty
/-- The call lock is answered. -/
def Locks (stage : Name → Stage (Vec 5 Fq)) (s : Strings) (τ : Name) (H' : Finset Party) : Prop :=
  (∃ c a z, stage τ = .ready c a z) ∧ ∃ p, s.sealed τ = some p ∧ ¬ s.locked τ ∧ H' ⊆ p.1
variable {Q : Type} {R : Q → Type} (e : Last C R)
theorem serve_unsealed (h : ¬ Seals stage s τ H) : e.serve stage (.seal τ H) s = pure (none, s) := by
  simp only [Last.serve]; split
  exacts [if_neg fun n => h ⟨⟨_, _, _, ‹_›⟩, ‹_›, n⟩, rfl]
theorem serve_unlocked (h : ¬ Locks stage s τ H') : e.serve stage (.lock τ l' S H') s = pure (none, s) := by
  simp only [Last.serve]; split
  exacts [if_neg fun n => h ⟨⟨_, _, _, ‹_›⟩, _, ‹_›, n⟩, rfl]
theorem keyed_unsealed (h : ¬ Seals stage s τ H) : keyed C E stage (.seal τ H) s = pure (none, s) := by
  simp only [keyed]; split
  exacts [if_neg fun n => h ⟨⟨_, _, _, ‹_›⟩, ‹_›, n⟩, rfl]
theorem keyed_unlocked (h : ¬ Locks stage s τ H') : keyed C E stage (.lock τ l' S H') s = pure (none, s) := by
  simp only [keyed]; split
  exacts [if_neg fun n => h ⟨⟨_, _, _, ‹_›⟩, _, ‹_›, n⟩, rfl]
end
/-- The host of the layer. -/
def naming : (x : Call Inner (Fin 8)) → State Holder E.Block Cover → Over (InReply C x × State Holder E.Block Cover)
  | .ora (.inl (.hide τ j sd)), s => (·, s) <$> (call (Sum.inl (Keyed.Call.ask sd (τ, j))) : Over Fine)
  | .ora (.inl (.h y)), s => (noting C (quiet C E) (·.pk) (.ora (.inl (.h y))) s).via side
  | .ora (.inr c), s => (noting C (quiet C E) (·.pk) (.ora (.inr c)) s).via side
  | .more x, s => (noting C (quiet C E) (·.pk) (.more x) s).via side
  | .moment x, s => (noting C (quiet C E) (·.pk) (.use (.moment x)) s).via side
  | .round x, s => (fun r => (r.1, s.1, s.2.1, r.2)) <$> keyed C E s.2.1.1.stage x s.2.2
/-- The first state. -/
def begun : PMF (Given × State Holder E.Block Cover) := (holders E).map fun k => (k.given, k, (.start, fun _ => none), .start)
/-- The signer with no lock secret, over the games on hidden names. -/
def toKeys : Layer Given (InReply C) Output Unit Named.Reply Bool where
  σ := State Holder E.Block Cover
  Z := Rest
  V := Rest.Ans
  ν := Rest.dist
  first _ := sample (begun E)
  host := naming C E
  last o s := (forges (quiet C E s.1) s.1.pk rel o s.2).via side
theorem keys_calls (B) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) (i) :
    Law.Calls (· matches .ask ..) ((toKeys C E rel).run B i) (0 + 1 * n + 0) := by
  have none {α : Type} (p : Prog Inner Sign.Inner.Ans α) (k) : Law.Calls (onBelow (· matches .ask ..)) (p.via side) k := by
    refine Law.calls_mono (Lock.calls_none (fun z => ?_) p) k.zero_le
    rcases z with (_ | _) | _
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  have all (τ) (l : List Party) : ∀ sd, Law.Calls (onBelow (· matches .ask ..)) (showAll τ l sd) 0 := by
    induction l with
    | nil => exact fun _ => trivial
    | cons j l ih => exact fun sd => ⟨le_rfl, fun _ => ih _⟩
  refine calls_all (toKeys C E rel) (fun _ => calls_sample _) (fun x s => ?_) (fun _ _ => none ..) b i
  rcases x with ((_ | _) | _) | _ | _ | x
  case ora.inl.hide => exact ⟨le_rfl, fun _ => trivial⟩
  case round =>
    refine Law.calls_map.2 (Law.calls_mono (n := 0) ?_ zero_le_one)
    rcases x with ⟨τ, H⟩ | ⟨τ, j⟩ | ⟨τ, l', S, H⟩ <;> simp only [keyed] <;> split
    · split
      · refine Law.calls_map.2 (calls_each (n := 0) fun j => ?_)
        split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      · trivial
    · trivial
    · split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · trivial
    · split
      · refine Law.calls_map.2 ?_
        split; exacts [calls_add (m := 0) (all ..) fun _ => Law.calls_map.2 (calls_sample _), calls_sample _]
      · trivial
    · trivial
  all_goals exact none ..

/-! ## The static code reads no mask -/
/-- The oracles of Inner, with 0 for each mask. -/
def unmasked : (z : Inner) → Prog Inner Sign.Inner.Ans z.Ans
  | .inl (.h y) => call (Sum.inl (Sign.Base.h y))
  | .inl (.hide ..) => pure 0
  | .inr c => call (Sum.inr c)
/-- A table with 0 for each mask. -/
def blank (G : (z : Inner) → z.Ans) : (z : Inner) → z.Ans
  | .inl (.h y) => G (.inl (.h y))
  | .inl (.hide ..) => 0
  | .inr c => G (.inr c)
theorem routed_quiet (k : Holder) :
    routed unmasked (quiet C E k) = { quiet C E k with ora := fun s z => (reading call s z).via unmasked } := by
  simp only [routed, quiet, Sign.late, Hop.via_bind, Hop.via_map, Table.via_sample, arm_via, ← read_via, ← written_via,
    ← fresh_via]
  rfl
variable {C E}
theorem fixed_blank {α : Type} (G) (p : Prog Inner Sign.Inner.Ans α) : fixed G (p.via unmasked) = fixed (blank G) p :=
  Labels.fixed_via (by rintro ((_ | _) | _) <;> rfl) p
/-- The call is neither a call for a mask nor a call of the lock. -/
def Plain : Sign.Call Inner (Fin 8) → Prop | .ora (.inl (.hide ..)) => False | .use (.lock _) => False | _ => True
theorem blind_serve (G) (k pk) {y} (h : Plain y) (s) :
    fixed (blank G) ((quiet C E k).serve C pk y s) = fixed G ((quiet C E k).serve C pk y s) := by
  rw [← fixed_blank, via_code, routed_quiet]
  rcases y with ((y | _) | _) | _ | _ | _
  · exact congrArg (fun p => fixed G (_ <$> p)) (reading_via unmasked s.2 _).symm
  all_goals first | exact h.elim | rfl
theorem blind_forges (G) (k pk o s) : fixed (blank G) ((quiet C E k).forges pk o s) = fixed G ((quiet C E k).forges pk o s) := by
  rw [← fixed_blank, via_forges, routed_quiet]; rfl

/-! ## The tables of the games on names -/
abbrev Cells := Rest ⊕ Keyed.Cell Key Handle Handle
abbrev Cells.Ans : Cells → Type := Two Rest.Ans (Keyed.Cell.Ans fun _ : Handle => Fine)
/-- The table with the oracles G, the names K and the private masks U. -/
def joined (G : (z : Inner) → z.Ans) (K : Handle → Key) (U : Handle × Handle → Fine) : (c : Cells) → c.Ans
  | .inl (.inl y) => G (.inl (.h y))
  | .inl (.inr c) => G (.inr c)
  | .inr (.base n x) => G (.inl (.hide x.1 x.2 n))
  | .inr (.own h x) => U (h, x)
  | .inr (.name h) => K h
def spot : Cells → (Inner ⊕ Handle) ⊕ Handle × Handle
  | .inl (.inl y) => .inl (.inl (.inl (.h y)))
  | .inl (.inr c) => .inl (.inl (.inr c))
  | .inr (.base n x) => .inl (.inl (.inl (.hide x.1 x.2 n)))
  | .inr (.own h x) => .inr (h, x)
  | .inr (.name h) => .inl (.inr h)
def same : (c : Cells) → Two (Two Sign.Inner.Ans fun _ => Key) (fun _ => Fine) (spot c) → c.Ans
  | .inl (.inl _), v | .inl (.inr _), v | .inr (.base ..), v | .inr (.own ..), v | .inr (.name _), v => v
theorem spot_injective : Injective spot := by
  rintro ((_ | _) | (⟨_, _, _⟩ | _ | _)) ((_ | _) | (⟨_, _, _⟩ | _ | _)) e <;> cases e <;> rfl
/-- A run on these tables as a run on Inner, with the names and the private masks drawn first. -/
def drawn (p : Prog Cells Cells.Ans Bool) : Prog Inner Sign.Inner.Ans Bool :=
  sample (unif (Handle × Handle → Fine)) >>= fun U => sample (unif (Handle → Key)) >>= fun K =>
    (((p.via fun c => same c <$> call (spot c)).via (fill U)).via (fill K))
theorem lazy_drawn (p : Prog Cells Cells.Ans Bool) :
    lazy (laws Rest.dist (Keyed.Cell.law fun _ => unif Fine)) p (fun _ => none) = lazy Sign.Inner.dist (drawn p) fun _ => none := by
  have a := Hops.tools.tables.1 _ _ _ _ _ (laws Rest.dist (Keyed.Cell.law fun _ => unif Fine))
    (laws (laws Sign.Inner.dist fun _ => unif Key) fun _ => unif Fine) spot same p spot_injective
    (by rintro ((_ | _) | (_ | _ | _)) <;> exact PMF.map_id _)
  have b := upfront (laws Sign.Inner.dist fun _ : Handle => unif Key) (p.via fun c => same c <$> call (spot c))
    (fun _ => none) (fun _ => none) fun _ => rfl
  have c (U : Handle × Handle → Fine) := upfront Sign.Inner.dist ((p.via fun c => same c <$> call (spot c)).via (fill U))
    (fun _ => none) (fun _ => none) fun _ => rfl
  refine a.symm.trans (b.trans ?_)
  simp only [Option.getD_none] at c ⊢
  simp only [c, drawn, lazy_sample]
  congr!
set_option maxRecDepth 4000 in
theorem fixed_drawn (G) (p : Prog Cells Cells.Ans Bool) : fixed G (drawn p) true =
    avg (unif (Handle × Handle → Fine)) fun U => avg (unif (Handle → Key)) fun K => fixed (joined G K U) p true := by
  refine (bind_true ..).trans (congrArg _ (funext fun U => (bind_true ..).trans (congrArg _ (funext fun K => congrArg (· true)
    ((congrArg _ ((Table.via_via ..).trans (Table.via_via ..))).trans (Labels.fixed_via (G := joined G K U) ?_ p))))))
  rintro ((_ | _) | (_ | _ | _)) <;> rfl
/-- The law of a program of the layer at a fixed table, under the host h of a game on names. -/
abbrev beneath {τ α : Type} (g : (c : Cells) → c.Ans)
    (h : (x : Named) → τ → Prog (Keyed.Cell Key Handle Handle) (Keyed.Cell.Ans fun _ : Handle => Fine) (x.Reply × τ))
    (p : Over α) (t : τ) : PMF (α × τ) := lawWith (fun y t => fixed g (Hop.under Rest.Ans h y t)) p t
theorem beneath_side {τ α : Type} (G K U h) (p : Prog Inner Sign.Inner.Ans α) (t : τ) :
    beneath (joined G K U) h (p.via side) t = (fixed (blank G) p).map (·, t) := by
  rw [fixed_told]
  refine with_via _ (fun z => ?_) p
  rcases z with (_ | _) | _
  exacts [with_call .., rfl, with_call ..]
theorem beneath_plain {τ : Type} (G K U h) {y} (p : Plain y) (s) (t : τ) :
    beneath (joined G K U) h ((noting C (quiet C E) (·.pk) y s).via side) t =
      (fixed G (noting C (quiet C E) (·.pk) y s)).map (·, t) := by
  rw [beneath_side, noting, fixed_map, fixed_map, blind_serve _ _ _ p]
variable (C E)
/-- The run of a caller on the layer over a game on names with the host h. -/
def boxed {τ : Type} (t : τ)
    (h : (x : Named) → τ → Prog (Keyed.Cell Key Handle Handle) (Keyed.Cell.Ans fun _ : Handle => Fine) (x.Reply × τ))
    (B : Given → Prog (Call Inner (Fin 8)) (InReply C) Output) : Prog Cells Cells.Ans Bool :=
  play ((fun y => (y.1, y.2, t)) <$> sample (begun E)) (Law.nest (naming C E) (Hop.under Rest.Ans h))
    (fun o s => ((forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2).via side).serve (Hop.under Rest.Ans h) s.2 >>= fun r => pure r.1) B
theorem box_chance {τ : Type} (t : τ) (h) (B) : (Hop.box (V := Keyed.Cell.Ans fun _ : Handle => Fine)
    (Keyed.Cell.law fun _ => unif Fine) t h fun _ => True).chance ((toKeys C E rel).run B) =
    (lazy Sign.Inner.dist (drawn (boxed C E rel t h B)) (fun _ => none) true).toReal := by
  rw [Hop.box, comp_on, chance_on, ← lazy_drawn]
  simp only [decide_true, Bool.and_true]
  rfl
theorem fixed_box {τ : Type} (t : τ) (h) (B) (G K U) : fixed (joined G K U) (boxed C E rel t h B) true =
    avg (holders E) fun k => val (fun x s => (beneath (joined G K U) h (naming C E x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
      (fun o s => fixed G (forges (quiet C E s.1.1) s.1.1.pk rel o s.1.2) true) (B k.given)
      ((k, (.start, fun _ => none), .start), t) := by
  rw [boxed, Lock.fixed_play, fixed_map, Labels.fixed_sample, Lock.avg_push, begun, Lock.avg_push]
  refine congrArg _ (funext fun y => Lock.val_congr (fun x s => (fixed_map ..).trans (congrArg _ (Lock.fixed_serve ..)))
    (fun o s => ?_) ..)
  rw [fixed_bind, Lock.fixed_serve]
  refine (congrArg (fun p : PMF _ => p.bind _ true) (beneath_side ..)).trans ?_
  rw [PMF.bind_map, forges_eq, blind_forges]
  simp only [comp_def, fixed_pure]
  exact congrArg (· true) (PMF.bind_pure _)
end Graupel.Falls.Signer
