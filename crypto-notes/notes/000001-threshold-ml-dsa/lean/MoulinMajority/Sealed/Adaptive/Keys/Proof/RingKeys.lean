import MoulinMajority.Sealed.Adaptive.Keys.Proof.RingBase
/-! # Spare keys and hedges are hidden until a fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.Many (runOut Spot Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.Thin (Single Reach ask_both underDraw pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}
open MoulinMajority.Sessions (fill_all puts_off puts_at)
open MoulinMajority.Adaptive.Sealed.Thin (known lazy_known show_each Calm fair_calm Holder Rest restLaw mayRead nameOf ringOf opened_iff find_hedge ring_names find_congr)
attribute [local irreducible] pairOf

theorem lazy_named (p : Prog _ (Many.Low Dig (Holder G) (Rest.Ans G) (Below G)) Bool) : lazy (lowLaw (restLaw G) (belowLaw G)) p (fun _ => none) true =
    avg (unif (Keys G)) fun κ => lazy (lowLaw (restLaw G) (belowLaw G)) (p.via (known (nameOf κ))) (fun _ => none) true := by
  have inj : Injective fun h : Holder G => (.inl (.name h) : Spot Dig (Holder G) (Rest G) ⊕ At G) := fun _ _ u => by cases u; rfl
  rw [← fill_all (ν := lowLaw (restLaw G) (belowLaw G)) (X := Keys G) (Y := Dig) (m := fun h κ => nameOf κ h) (T := fun _ => none) (l := Finset.univ.toList)
    inj (fun h κ => nameOf κ h) (fun h κ y => h.elim (fun p => (update κ.1 p y, κ.2)) fun i => (κ.1, update κ.2 i y)) (fun _ y => y) (fun _ _ => rfl)
    (fun _ => PMF.map_id _) (fun h _ _ => by cases h <;> simp [nameOf]) (fun h _ _ => by cases h <;> simp [nameOf])
    (fun h h' _ _ u => by cases h <;> cases h' <;> simp_all [nameOf, update_of_ne]) p (Finset.nodup_toList _) fun _ _ => rfl]
  exact congrArg _ (funext fun κ => lazy_known _ _ p _ _ (fun c u => puts_off fun h _ => (u h).symm) fun h => puts_at inj (Finset.mem_toList.2 (Finset.mem_univ h)))
def place₁ : At G → Spot Dig (Holder G) (Rest G) ⊕ At G
  | .inl (.inl (.base (.keyed k u))) => .inl (.base k (.inl u))
  | .inl (.inl (.base (.draw k s))) => .inl (.base k (.inr s))
  | .inl (.inr (.run none rid p)) => .inl (.own (.inl p) (.inl (.run rid p)))
  | .inl (.inr (.echo none a b v e)) => .inl (.own (.inl (pairOf a b)) (.inl (.echo a b v e)))
  | .inl (.inr (.mark none l a b v)) => .inl (.own (.inl (pairOf a b)) (.inl (.mark l a b v)))
  | .inl (.inl (.drawn i s)) => .inl (.own (.inr i) (.inr s))
  | z => .inr z
def back₁ : Spot Dig (Holder G) (Rest G) ⊕ At G → Option (At G)
  | .inl (.base k (.inl u)) => some (.inl (.inl (.base (.keyed k u))))
  | .inl (.base k (.inr s)) => some (.inl (.inl (.base (.draw k s))))
  | .inl (.own _ (.inl u)) => some (.inl (.inr (spareOf u)))
  | .inl (.own (.inr i) (.inr s)) => some (.inl (.inl (.drawn i s)))
  | .inl _ => none
  | .inr z => some z
def as₁ : (z : At G) → Many.Low Dig (Holder G) (Rest.Ans G) (Below G) (place₁ z) → Below G z
  | .inl (.inl (.base x)) => match x with
    | .nonce .. | .secret .. | .hash _ | .keyed .. | .draw .. | .seeds .. | .streams .. | .bindKey .. | .bindSeed .. | .dither .. | .markHash ..
    | .cover .. => fun y => y
  | .inl (.inl (.echo ..)) | .inl (.inl (.mark ..)) | .inl (.inl (.nonce ..)) | .inl (.inl (.cover ..)) | .inl (.inl (.markHash ..)) | .inl (.inl (.key ..))
  | .inl (.inl (.bindKey ..)) | .inl (.inl (.streams ..)) | .inl (.inl (.seeds ..)) | .inl (.inl (.bindSeed ..)) | .inl (.inl (.dither ..))
  | .inl (.inl (.drawn ..)) | .inl (.inl (.secret ..)) | .inl (.inl (.beside ..)) | .inr _ => fun y => y
  | .inl (.inr (.base _)) | .inl (.inr (.echo none ..)) | .inl (.inr (.echo (some _) ..)) | .inl (.inr (.mark none ..)) | .inl (.inr (.mark (some _) ..))
  | .inl (.inr (.run none ..)) | .inl (.inr (.run (some _) ..)) | .inl (.inr (.coins ..)) | .inl (.inr (.table ..)) | .inl (.inr (.flow ..))
  | .inl (.inr (.off ..)) | .inl (.inr (.idle ..)) | .inl (.inr (.wide ..)) | .inl (.inr (.given ..)) | .inl (.inr (.beside ..)) => fun y => y
def over₁ (G : Setup) : Kit G (Up Dig (Holder G) (Rest.Ans G) (Below G)) where
  ora z := .ask (.inr (.inr z)) .ret
  meet _
    | .keyed k u => .ask (.inl (.ask k (.inl u))) .ret
    | .draw k s => .ask (.inl (.ask k (.inr s))) .ret
    | x => side (.base x)
  more _ x := far (.base x)
  eval _ u := .ask (.inl (.eval (.inl u.pair) (.inl u))) .ret
  drawn _ i s := .ask (.inl (.eval (.inr i) (.inr s))) .ret
  secret _ i s := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => side (.base (.secret dr i s.1))
  nonce _ i s := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => side (.base (.nonce dr i s.1))
  seeds _ i s th := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => do side (.base (.seeds (← side (.base (.secret dr i s.1))) th i))
  coins _ i s t j := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => do far (.base (.coins (← side (.base (.secret dr i s.1))) t i j))
  ring _ i := do pure (← each G.n fun j => .ask (.inl (.show (.inl (pairOf i j)))) .ret, ← .ask (.inl (.show (.inr i))) .ret)
theorem keysHidden : Hides (open₀ G) (open₁ G) := fun B v m hv _ hm => by
  have : ∀ x : Rest G, Countable (Rest.Ans G x) := fun x => by rcases x with x | x; cases x; all_goals infer_instance
  have all (k : Holder G) : k ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ k)
  have within {P : Many.Ask Dig (Holder G) (Rest G) ⊕ At G → Prop} (a : ∀ z, P (.inr z)) (b : ∀ k, P (.inl (.show k))) (c : ∀ k x, mayRead k x → P (.inl (.eval k x))) :
      (over₁ G).Within P := ⟨fun _ => ⟨a _, fun _ => trivial⟩, fun _ _ => ⟨c _ _ rfl, fun _ => trivial⟩, fun _ _ _ => ⟨c _ _ trivial, fun _ => trivial⟩,
    fun _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => trivial⟩⟩, fun _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => trivial⟩⟩,
    fun _ _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => ⟨a _, fun _ => trivial⟩⟩⟩, fun _ _ _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => ⟨a _, fun _ => trivial⟩⟩⟩,
    fun _ _ => (Only.each fun _ => by exact ⟨b _, fun _ => trivial⟩).bind fun _ => ⟨b _, fun _ => trivial⟩⟩
  refine near_of (restLaw G) (may := mayRead) (fits := fun _ _ => True) (fun k u => (u (all k)).elim) (Finset.nodup_toList _) (over₁ G) (.pure ())
    (fun _ => { keys := 0 }) (fun _ => rfl) (fun K x => by cases x <;> exact ⟨_, _, rfl, rfl⟩) (fun K x => ⟨_, _, rfl, rfl⟩)
    (within (fun _ => rfl) (fun _ => rfl) fun _ _ _ => rfl) hv
    (fun _ => Fair.runOut (c := fun _ => false) (Inv := fun _ _ g => g.d = Finset.univ.toList ∧ g.dead = []) (fun q K g _ => fair_calm all (by simpa using hm)
      ((within (fun _ => trivial) (fun _ => trivial) fun _ _ => id).host q K (fun x _ => by cases x <;> exact ⟨trivial, fun _ => trivial⟩)
        fun x _ => ⟨trivial, fun _ => trivial⟩) g) _ 0 _ _ (calls_none _) ⟨rfl, rfl⟩)
    (fun late => if late then open₁ G else open₀ G) fun late => ?_
  rw [avg_pure, lazy_named]
  refine congrArg _ (funext fun κ => ?_)
  have law (z : At G) : (lowLaw (restLaw G) (belowLaw G) (place₁ z)).map (as₁ z) = belowLaw G z := by
    rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | (_ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _)) | z <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
  have back (z : At G) : back₁ (place₁ z) = some z := by
    rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, x⟩) | (_ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _)) | z <;> first | rfl | (cases x <;> rfl)
  rw [← tools.tables.1 _ _ _ _ _ _ _ place₁ as₁ _ (fun a b u => Option.some.inj ((back a).symm.trans ((congrArg back₁ u).trans (back b)))) law]
  refine congrArg (lazy _ · _ true) (Kit.joint _ _ _ _ _ (fun K => K.fallen.flatMap (ringOf κ)) (fun _ => κ) (ringOf κ) (fun _ => [])
    (fun _ _ => by cases late <;> rfl) (fun K x => ?_) (fun _ _ => by cases late <;> rfl) (fun _ u _ => by cases late <;> cases u <;> rfl)
    (fun _ _ _ _ => by cases late <;> rfl) (fun _ _ _ _ _ => by cases late <;> rfl) (fun _ _ _ _ _ _ => by cases late <;> rfl) (fun _ j s => ?_)
    (fun _ _ _ s => by simp only [List.append_nil]; cases late <;> rfl) (fun _ _ => rfl) (fun _ _ _ => by simp) (B ()) { keys := 0 })
  swap
  · simp only [over₁, serve_bind', Hop.via_bind, show_each, ringOf, ← List.append_assoc]
    cases late <;> rfl
  cases late
  · cases x <;> rfl
  cases x with
  | keyed y u =>
    simp only [over₁, Prog.serve]
    rw [Many.low_late (P := fun p => decide (p.2 = y ∧ mayRead p.1 (.inl u))) (by simp)]
    simp only [open₁, if_true, Vault.ask, Thin.bare]
    cases e : List.find? _ (K.fallen.flatMap (ringOf κ)) with
    | none =>
      rw [if_neg fun w => ?_]; · rfl
      obtain ⟨i, a, j, b⟩ := opened_iff.1 ⟨w.1, w.2.1⟩
      exact List.find?_eq_none.1 e (.inl u.pair, κ.1 u.pair) (List.mem_flatMap.2 ⟨i, a, List.mem_append_left _ (List.mem_ofFn.2 ⟨j, by rw [b]⟩)⟩)
        (decide_eq_true ⟨w.2.2.symm, rfl⟩)
    | some p =>
      have a := List.mem_of_find?_eq_some e
      have b : p.2 = y ∧ mayRead p.1 (.inl u) := by simpa using List.find?_some e
      obtain ⟨p | p, n⟩ := p
      swap; · exact b.2.elim
      obtain ⟨rfl, rfl⟩ : n = y ∧ p = u.pair := b
      have c : ∃ i ∈ K.fallen, ∃ j, pairOf i j = u.pair := by
        simp only [List.mem_flatMap, ringOf, List.mem_append, List.mem_ofFn, List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and, or_false] at a
        obtain ⟨i, a, j, b, -⟩ := a
        exact ⟨i, a, j, b⟩
      rw [if_pos ⟨(opened_iff.2 c).1, (opened_iff.2 c).2, ring_names a⟩]
      cases u <;> rfl
  | draw y s =>
    simp only [over₁, Prog.serve]
    rw [Many.low_late (P := fun p => decide (p.2 = y ∧ mayRead p.1 (.inr s))) (by simp), find_congr (P' := fun p => p.1.elim (fun _ => false) (κ.2 · = y)) fun p u => by
      have := ring_names u
      obtain ⟨p | p, n⟩ := p <;> simp_all [mayRead, nameOf], find_hedge]
    simp only [open₁, if_true, Vault.ask, Thin.bare]
    cases K.fallen.find? (κ.2 · = y) <;> rfl
  | _ => rfl
end MoulinMajority.Adaptive.Sealed.Keys.Ringing
