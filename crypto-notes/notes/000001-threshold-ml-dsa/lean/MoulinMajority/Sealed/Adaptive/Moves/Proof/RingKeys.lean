import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingBase
/-! # Spare keys and hedges are hidden until a fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Many (runOut Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (Single pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}
open MoulinMajority.Sessions (fill_all puts_off puts_at)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (known lazy_known show_each Calm fair_calm Holder nameOf ringOf find_hedge ring_names find_congr)
attribute [local irreducible] pairOf facing

/-- What is read under a spare key: a run key or a tag, or a late pad. -/
abbrev Under (G : Setup) := Keying G ⊕ Dig × Labels G
abbrev Rest (G : Setup) := Under G ⊕ Source
abbrev Rest.Ans (G : Setup) : Rest G → Type := Two (Two Keying.Ans fun _ => Pad) fun _ => Dig
def keyingLaw : (u : Keying G) → PMF u.Ans | .run .. => unif _ | .echo .. => unif _ | .mark .. => unif _
def restLaw (G : Setup) : (x : Rest G) → PMF (Rest.Ans G x) := laws (laws keyingLaw fun _ => unif Pad) fun _ => unif Dig
def mayRead : Holder G → Rest G → Prop | .inl _, .inl _ => True | .inr _, .inr _ => True | _, _ => False
abbrev Boxed (G : Setup) := Many.Low Dig (Holder G) (Rest.Ans G) (Below G)
theorem lazy_named (p : Prog _ (Boxed G) Bool) : lazy (lowLaw (restLaw G) (belowLaw G)) p (fun _ => none) true =
    avg (unif (Keys G)) fun κ => lazy (lowLaw (restLaw G) (belowLaw G)) (p.via (known (nameOf κ))) (fun _ => none) true := by
  have inj : Injective fun h : Holder G => (.inl (.name h) : Many.Spot Dig (Holder G) (Rest G) ⊕ At G) := fun _ _ u => by cases u; rfl
  rw [← fill_all (ν := lowLaw (restLaw G) (belowLaw G)) (X := Keys G) (Y := Dig) (m := fun h κ => nameOf κ h) (T := fun _ => none) (l := Finset.univ.toList)
    inj (fun h κ => nameOf κ h) (fun h κ y => h.elim (fun p => (update κ.1 p y, κ.2)) fun i => (κ.1, update κ.2 i y)) (fun _ y => y) (fun _ _ => rfl)
    (fun _ => PMF.map_id _) (fun h _ _ => by cases h <;> simp [nameOf]) (fun h _ _ => by cases h <;> simp [nameOf])
    (fun h h' _ _ u => by cases h <;> cases h' <;> simp_all [nameOf, update_of_ne]) p (Finset.nodup_toList _) fun _ _ => rfl]
  exact congrArg _ (funext fun κ => lazy_known _ _ p _ _ (fun c u => puts_off fun h _ => (u h).symm) fun h => puts_at inj (Finset.mem_toList.2 (Finset.mem_univ h)))
/-- The cell of the box that stands for a cell of the games. A cell under a spare key lies in the box if its labels name its direction. -/
def place₁ : (z : At G) → Σ c, Boxed G c → Below G z
  | .inl (.inl (.base (.keyed k u))) => ⟨.inl (.base k (.inl (.inl u))), id⟩
  | .inl (.inl (.base (.draw k s))) => ⟨.inl (.base k (.inr s)), id⟩
  | .inl (.inr (.base (.pad k rid n))) => ⟨.inl (.base k (.inl (.inr (rid, n)))), id⟩
  | .inl (.inr (.run none rid p n)) => ⟨.inl (.own (.inl p) (.inl (.inl (.run rid n)))), id⟩
  | .inl (.inr (.echo none a b n v e)) => if (a, b) = facing (marks none) (pairOf a b) n then ⟨.inl (.own (.inl (pairOf a b)) (.inl (.inl (.echo n v e)))), id⟩
      else ⟨.inr (.inl (.inr (.echo none a b n v e))), id⟩
  | .inl (.inr (.mark none l a b n v)) => if (a, b) = facing (nums none) (pairOf a b) n then ⟨.inl (.own (.inl (pairOf a b)) (.inl (.inl (.mark l n v)))), id⟩
      else ⟨.inr (.inl (.inr (.mark none l a b n v))), id⟩
  | .inl (.inr (.pad none rid a b n)) => if (a, b) = facing (marks none) (pairOf a b) n then ⟨.inl (.own (.inl (pairOf a b)) (.inl (.inr (rid, n)))), id⟩
      else ⟨.inr (.inl (.inr (.pad none rid a b n))), id⟩
  | .inl (.inl (.drawn i s)) => ⟨.inl (.own (.inr i) (.inr s)), id⟩
  | z => ⟨.inr z, id⟩
def back₁ : Many.Spot Dig (Holder G) (Rest G) ⊕ At G → Option (At G)
  | .inl (.base k (.inl (.inl u))) => some (.inl (.inl (.base (.keyed k u))))
  | .inl (.base k (.inl (.inr x))) => some (.inl (.inr (.base (.pad k x.1 x.2))))
  | .inl (.base k (.inr s)) => some (.inl (.inl (.base (.draw k s))))
  | .inl (.own (.inl p) (.inl (.inl (.run rid n)))) => some (.inl (.inr (.run none rid p n)))
  | .inl (.own (.inl p) (.inl (.inl (.echo n v e)))) => let x := facing (marks none) p n; some (.inl (.inr (.echo none x.1 x.2 n v e)))
  | .inl (.own (.inl p) (.inl (.inl (.mark l n v)))) => let x := facing (nums none) p n; some (.inl (.inr (.mark none l x.1 x.2 n v)))
  | .inl (.own (.inl p) (.inl (.inr y))) => let x := facing (marks none) p y.2; some (.inl (.inr (.pad none y.1 x.1 x.2 y.2)))
  | .inl (.own (.inr i) (.inr s)) => some (.inl (.inl (.drawn i s)))
  | .inl _ => none
  | .inr z => some z
def Stands (z : At G) (c : Σ c, Boxed G c → Below G z) : Prop := back₁ c.1 = some z ∧ (lowLaw (restLaw G) (belowLaw G) c.1).map c.2 = belowLaw G z
theorem place_spec (z : At G) : Stands z (place₁ z) := by
  rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | (x | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | z
  · rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact ⟨rfl, PMF.map_id _⟩
  case inl.inr.base => cases x <;> exact ⟨rfl, PMF.map_id _⟩
  case inl.inr.echo.none | inl.inr.mark.none | inl.inr.pad.none =>
    rw [place₁]; split_ifs with u
    exacts [⟨by simp only [back₁, ← u], PMF.map_id _⟩, ⟨rfl, PMF.map_id _⟩]
  all_goals exact ⟨rfl, PMF.map_id _⟩
def route₁ (z : At G) : Prog _ (Boxed G) (Below G z) := (place₁ z).2 <$> call (place₁ z).1
theorem route_echo {a b n v e} {p : Party G × Party G} (h : (a, b) = facing (marks none) p n) (u : pairOf a b = p) :
    route₁ (.inl (.inr (.echo none a b n v e))) = call (R := Boxed G) (.inl (.own (.inl p) (.inl (.inl (.echo n v e))))) := by
  subst u; rw [route₁, place₁, if_pos h]; rfl
theorem route_mark {l a b n v} {p : Party G × Party G} (h : (a, b) = facing (nums none) p n) (u : pairOf a b = p) :
    route₁ (.inl (.inr (.mark none l a b n v))) = call (R := Boxed G) (.inl (.own (.inl p) (.inl (.inl (.mark l n v))))) := by
  subst u; rw [route₁, place₁, if_pos h]; rfl
theorem route_pad {rid a b n} {p : Party G × Party G} (h : (a, b) = facing (marks none) p n) (u : pairOf a b = p) :
    route₁ (.inl (.inr (.pad none rid a b n))) = call (R := Boxed G) (.inl (.own (.inl p) (.inl (.inr (rid, n))))) := by
  subst u; rw [route₁, place₁, if_pos h]; rfl
def lockOf : Lock G → Under G | .keyed R u => .inl (keying none R u) | .pad R rid x => .inr (rid, marks none R x.1 x.2)
def lockAs : (u : Lock G) → Rest.Ans G (.inl (lockOf u)) → u.Ans
  | .keyed _ (.run ..), y => y | .keyed _ (.echo ..), y => y | .keyed _ (.mark ..), y => y | .pad .., y => y
def over₁ (G : Setup) : Kit G (Up Dig (Holder G) (Rest.Ans G) (Below G)) where
  ora z := .ask (.inr (.inr z)) .ret
  meet _
    | .keyed k u => .ask (.inl (.ask k (.inl (.inl u)))) .ret
    | .draw k s => .ask (.inl (.ask k (.inr s))) .ret
    | x => side (.base x)
  more _
    | .pad k rid n => .ask (.inl (.ask k (.inl (.inr (rid, n))))) .ret
    | x => far (.base x)
  eval _ u := .ask (.inl (.eval (.inl u.pair) (.inl (lockOf u)))) fun y => .ret (lockAs u y)
  drawn _ i s := .ask (.inl (.eval (.inr i) (.inr s))) .ret
  secret _ i s := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => side (.base (.secret dr i (s.1 % 2 ^ 64)))
  nonce _ i s := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => side (.base (.nonce dr i (s.1 % 2 ^ 64)))
  seeds _ i s th := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => do side (.base (.seeds (← side (.base (.secret dr i (s.1 % 2 ^ 64)))) th (G.point i)))
  coins _ i s t j := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => do far (.base (.coins (← side (.base (.secret dr i (s.1 % 2 ^ 64)))) t i j))
  ring _ i := do pure (← each G.n fun j => .ask (.inl (.show (.inl (pairOf i j)))) .ret, ← .ask (.inl (.show (.inr i))) .ret)
theorem find_spare (K : Vault G) (κ : Keys G) (y : Dig) (x : Under G) : (K.fallen.flatMap (ringOf κ)).find? (fun p => decide (p.2 = y ∧ mayRead p.1 (.inl x))) =
    (Vault.spare { K with keys := κ } y).map fun p => (.inl p, κ.1 p) := by
  rw [Vault.spare]; dsimp only
  induction K.fallen with
  | nil => rfl
  | cons i F ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.find?_append, List.find?_append, ih, ringOf, List.find?_append, List.ofFn_eq_map, List.find?_map, List.find?_map,
      Option.map_or, Option.map_map]
    simp [mayRead, comp_def]
theorem spare_pair {K : Vault G} {y p} (h : Vault.spare K y = some p) : ∃ i j, p = pairOf i j := by
  obtain ⟨i, -, u⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some h)
  obtain ⟨j, -, u⟩ := List.mem_map.1 u
  exact ⟨i, j, u.symm⟩
/-- The host of the games before and after the step. -/
abbrev level₁ (G : Setup) (late : Bool) : Kit G (Below G) := if late then open₁ G else open₀ G
variable (κ : Keys G) (late : Bool)
/-- Code over the box, on the shown names s, makes the calls of code over the cells. -/
abbrev Does (s : List (Holder G × Dig)) (p : Prog _ (Up Dig (Holder G) (Rest.Ans G) (Below G)) α) (q : Low G α) : Prop :=
  (p.serve (low mayRead (fun _ _ => True) late) s).via (known (nameOf κ)) = (·, s) <$> q.via route₁
theorem does_meet (K : Vault G) (x) : Does κ late (K.fallen.flatMap (ringOf κ)) ((over₁ G).meet K x) ((level₁ G late).meet { K with keys := κ } x) := by
  unfold Does
  cases late
  · cases x <;> rfl
  cases x with
  | keyed y u =>
    simp only [over₁, Prog.serve]
    rw [Many.low_late (P := fun p => decide (p.2 = y ∧ mayRead p.1 (.inl (.inl u)))) (by simp), find_spare]
    show _ = _ <$> ((Vault.spare { K with keys := κ } y).elim _ _ : Low G _).via route₁
    cases e : Vault.spare { K with keys := κ } y with
    | none => rfl
    | some p =>
      obtain ⟨i, j, rfl⟩ := spare_pair e
      simp only [Option.map_some, Option.elim_some, if_true]
      cases u with
      | run => rfl
      | echo => show _ = _ <$> (route₁ _ >>= _); rw [route_echo rfl (pair_facing _ i j _)]; rfl
      | mark => show _ = _ <$> (route₁ _ >>= _); rw [route_mark rfl (pair_facing _ i j _)]; rfl
  | draw y s =>
    simp only [over₁, Prog.serve]
    rw [Many.low_late (P := fun p => decide (p.2 = y ∧ mayRead p.1 (.inr s))) (by simp), find_congr (P' := fun p => p.1.elim (fun _ => false) (κ.2 · = y)) fun p u => by
      have := ring_names u
      obtain ⟨p | p, n⟩ := p <;> simp_all [mayRead, nameOf], find_hedge]
    simp only [level₁, open₁, if_true, meeting, Vault.ask, Thin.bare]
    cases K.fallen.find? (κ.2 · = y) <;> rfl
  | _ => rfl
theorem does_more (K : Vault G) (x) : Does κ late (K.fallen.flatMap (ringOf κ)) ((over₁ G).more K x) ((level₁ G late).more { K with keys := κ } x) := by
  unfold Does
  cases late
  · cases x <;> rfl
  cases x with
  | pad y rid n =>
    simp only [over₁, Prog.serve]
    rw [Many.low_late (P := fun p => decide (p.2 = y ∧ mayRead p.1 (.inl (.inr (rid, n))))) (by simp), find_spare]
    show _ = _ <$> ((Vault.spare { K with keys := κ } y).elim _ _ : Low G _).via route₁
    cases e : Vault.spare { K with keys := κ } y with
    | none => rfl
    | some p =>
      obtain ⟨i, j, rfl⟩ := spare_pair e
      simp only [Option.map_some, Option.elim_some, if_true]
      show _ = _ <$> (route₁ _ >>= _); rw [route_pad rfl (pair_facing _ i j _)]; rfl
  | _ => rfl
theorem does_eval (κ' u s) : Does κ late s ((over₁ G).eval κ' u) ((level₁ G late).eval κ u) := by
  unfold Does
  cases late
  · rcases u with ⟨R, _ | _ | _⟩ | _ <;> rfl
  rcases u with ⟨R, _ | _ | _⟩ | _
  · rfl
  · show _ = _ <$> (route₁ (.inl (.inr (.echo ..))) >>= _); rw [route_echo (facing_own marks_swap ..) rfl]; rfl
  · show _ = _ <$> (route₁ (.inl (.inr (.mark ..))) >>= _); rw [route_mark (facing_own nums_swap ..) rfl]; rfl
  · show _ = _ <$> (route₁ (.inl (.inr (.pad ..))) >>= _); rw [route_pad (facing_own marks_swap ..) rfl]; rfl
theorem keysHidden : Hides (open₀ G) (open₁ G) := fun B v m hv _ hm => by
  have : ∀ x : Rest G, Countable (Rest.Ans G x) := fun x => by rcases x with (x | x) | x; cases x; all_goals infer_instance
  have all (k : Holder G) : k ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ k)
  have within {P : Many.Ask Dig (Holder G) (Rest G) ⊕ At G → Prop} (a : ∀ z, P (.inr z)) (b : ∀ k, P (.inl (.show k))) (c : ∀ k x, mayRead k x → P (.inl (.eval k x))) :
      (over₁ G).Within P := ⟨fun _ => ⟨a _, fun _ => trivial⟩, fun _ _ => ⟨c _ _ trivial, fun _ => trivial⟩, fun _ _ _ => ⟨c _ _ trivial, fun _ => trivial⟩,
    fun _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => trivial⟩⟩, fun _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => trivial⟩⟩,
    fun _ _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => ⟨a _, fun _ => trivial⟩⟩⟩, fun _ _ _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => ⟨a _, fun _ => trivial⟩⟩⟩,
    fun _ _ => (Only.each fun _ => by exact ⟨b _, fun _ => trivial⟩).bind fun _ => ⟨b _, fun _ => trivial⟩⟩
  refine near_of (restLaw G) (may := mayRead) (fits := fun _ _ => True) (fun k u => (u (all k)).elim) (Finset.nodup_toList _) (over₁ G) (.pure ())
    (fun _ => { keys := 0 }) (fun _ => rfl) (fun K x => by cases x <;> exact ⟨_, _, rfl, rfl⟩) (fun K x => by cases x <;> exact ⟨_, _, rfl, rfl⟩)
    (within (fun _ => rfl) (fun _ => rfl) fun _ _ _ => rfl) hv
    (fun _ => Fair.runOut (c := fun _ => false) (Inv := fun _ _ g => g.d = Finset.univ.toList ∧ g.dead = []) (fun q K g _ => fair_calm all (by simpa using hm)
      ((within (fun _ => trivial) (fun _ => trivial) fun _ _ => id).host q K (fun x _ => by cases x <;> exact ⟨trivial, fun _ => trivial⟩)
        fun x _ => by cases x <;> exact ⟨trivial, fun _ => trivial⟩) g) _ 0 _ _ (calls_none _) ⟨rfl, rfl⟩)
    (level₁ G) fun late => ?_
  rw [avg_pure, lazy_named]
  refine congrArg _ (funext fun κ => ?_)
  rw [← tools.tables.1 _ _ _ _ _ _ _ (fun z => (place₁ z).1) (fun z => (place₁ z).2) _
    (fun a b u => Option.some.inj ((place_spec a).1.symm.trans ((congrArg back₁ u).trans (place_spec b).1))) fun z => (place_spec z).2]
  refine congrArg (lazy _ · _ true) (Kit.joint _ _ _ _ route₁ (fun K => K.fallen.flatMap (ringOf κ)) (fun _ => κ) (ringOf κ) (fun _ => [])
    (fun _ _ => by cases late <;> rfl) (does_meet κ late) (does_more κ late) (does_eval κ late)
    (fun _ _ _ _ => by cases late <;> rfl) (fun _ _ _ _ _ => by cases late <;> rfl) (fun _ _ _ _ _ _ => by cases late <;> rfl) (fun _ j s => ?_)
    (fun _ _ _ s => by simp only [List.append_nil]; cases late <;> rfl) (fun _ _ => rfl) (fun _ _ _ => by simp) (B ()) { keys := 0 })
  simp only [over₁, serve_bind', Hop.via_bind, show_each, ringOf, ← List.append_assoc]
  cases late <;> rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
