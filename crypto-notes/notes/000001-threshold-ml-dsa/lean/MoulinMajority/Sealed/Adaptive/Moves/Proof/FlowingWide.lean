import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingBase
/-! # The keys of wide integers as names of a second box -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
variable {m : ℕ} {b : Book G}

abbrev Wides : Unit → Type := fun _ => Fin 4 → Stream
def widesLaw : (x : Unit) → PMF (Wides x) := fun _ => unif _
/-- The reads as calls of the second box. -/
def widing : (a : Read G) → Keyring G → Prog (Many.Ask Dig (Seeded G) Unit ⊕ At G) (Many.Up Dig (Seeded G) Wides (Below G)) (a.Ans × Keyring G)
  | .source k, s => .ask (.inl (.show k)) fun n => .ret (n, s ++ [(k, n)])
  | .wide k, s => .ask (.inl (.eval k ())) fun v => .ret (v, s)
  | .wider y, s => .ask (.inl (.ask y ())) fun v => .ret (v, s)
  | a, s => (·, s) <$> (after false true true a).via fun z => .ask (.inr z) .ret
abbrev WideAt (G : Setup) := Many.Spot Dig (Seeded G) Unit ⊕ At G
abbrev Wided (G : Setup) : WideAt G → Type := Many.Low Dig (Seeded G) Wides (Below G)
abbrev widedLaw (G : Setup) : (z : WideAt G) → PMF (Wided G z) := lowLaw widesLaw (belowLaw G)
abbrev joint' (late : Bool) := Law.nest (widing (G := G)) (low (Y := Wides) (V := Below G) (fun _ _ => True) (fun _ _ => True) late)
/-- The cells that the second box passes by. -/
def Other : At G → Prop | .inl (.inr (.source ..)) | .inl (.inr (.wide ..)) | .inl (.inr (.base (.wide _))) => False | _ => True
theorem plain_other {z : At G} (h : Plain z) : Other z := by
  unfold Other; split
  exacts [h.1, h.2 trivial, h.2 trivial, trivial]
inductive Wider : WideAt G → At G → Prop
  | side {z} : Other z → Wider (.inr z) z
  | name i u th : Wider (.inl (.name (i, u, th))) (.inl (.inr (.source i u th)))
  | base y : Wider (.inl (.base y ())) (widerAt y)
  | own i u th : Wider (.inl (.own (i, u, th) ())) (.inl (.inr (.wide i u th)))
theorem wider_pairs : Many.Pairs (Wided G) (Below G) Wider :=
  ⟨fun u v => by cases u <;> cases v <;> rfl, fun u v => by cases u <;> cases v <;> first | rfl | (rename_i o; exact o.elim), fun u => by cases u <;> rfl⟩
theorem wide_eq (late : Bool) {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) : ∀ T T', Many.Twin Wider T T' →
    lazy (widedLaw G) (runOut p (joint' late) (b.keys, b.keys)) T true = lazy (belowLaw G) (p.via (after false true late)) T' true := by
  induction h with
  | ret => intros; rfl
  | draw _ ih =>
    exact fun T T' i => (lazy_drawn ..).trans ((le_antisymm (avg_le_avg fun c u => (ih c u T T' i).le) (avg_le_avg fun c u => (ih c u T T' i).ge)).trans (lazy_drawn ..).symm)
  | move u _ ih => exact fun T T' i => u.keys ▸ ih T T' i
  | @ask b a K u _ h =>
    intro T T' i
    have side {T T'} (i : Many.Twin Wider T T') (z : At G) (o : Other z) {k k'} (next : ∀ v T T', Many.Twin Wider T T' → lazy (widedLaw G) (k v) T true = lazy (belowLaw G) (k' v) T' true) :
        lazy (widedLaw G) (.ask (.inr z) k) T true = lazy (belowLaw G) (.ask z k') T' true :=
      i.ask wider_pairs (.side o) (fun v => v) (fun _ => .rfl) (PMF.map_id _) fun v _ _ _ _ => next v _ _
    have base {T T'} (i : Many.Twin Wider T T') (y) {k k'} (next : ∀ v T T', Many.Twin Wider T T' → lazy (widedLaw G) (k v) T true = lazy (belowLaw G) (k' v) T' true) :
        lazy (widedLaw G) (.ask (.inl (.base y ())) k) T true = lazy (belowLaw G) (.ask (widerAt y) k') T' true :=
      i.ask wider_pairs (.base y) (fun v => v) (fun _ => .rfl) (PMF.map_id _) fun v _ _ _ _ => next v _ _
    have name (k : Seeded G) {K K'} (next : ∀ v T T', Many.Twin Wider T T' → lazy (widedLaw G) (K v) T true = lazy (belowLaw G) (K' v) T' true) :
        lazy (widedLaw G) (.ask (.inl (.name k)) K) T true = lazy (belowLaw G) (.ask (sourceAt k) K') T' true :=
      i.ask wider_pairs (.name k.1 k.2.1 k.2.2) (fun v => v) (fun _ => .rfl) (PMF.map_id _) fun v _ _ _ _ => next v _ _
    rw [runOut_ask]
    show _ = lazy _ (after false true late a >>= _) T' true
    cases a with
    | cell z => exact side i z (plain_other u) h
    | ask y x => rcases x with n | n; exacts [side i (baseAt y (.inl n)) trivial h, side i (baseAt y (.inr n)) trivial h]
    | run h' rid p n first => cases first; exacts [side i (.inl (.inr (.run h' rid p n))) trivial h, side i (.inl (.inl (.key rid p))) trivial h]
    | seeds k => exact side i (seedsAt k) trivial h
    | flow h' rid x y R sure =>
      cases sure
      · exact side i (.inl (.inr (.flow rid x y))) trivial fun f _ _ i => side i (.inl (.inr (.off h' rid x y))) trivial fun o _ _ i =>
          side i (padAt ..) trivial fun w => h (f + o, w)
      · exact side i (.inl (.inr (.flow rid x y))) trivial fun f _ _ i => side i (padAt ..) trivial fun w => h (f, w)
    | pad => exact side i (padAt ..) trivial h
    | source k => exact name k h
    | wide k =>
      cases late
      · exact name k fun y _ _ i => base i y h
      · exact i.ask wider_pairs (.own k.1 k.2.1 k.2.2) (fun v => v) (fun _ => .rfl) (PMF.map_id _) fun v _ _ _ _ => h v _ _
    | wider y =>
      cases late
      · exact base i y h
      simp only [joint', Law.nest, widing, Prog.serve, Many.low, if_true]
      split
      · next q e => have v := List.find?_some e; exact (u q (List.mem_of_find?_eq_some e) (by simpa using v)).elim
      · exact base i y h
    | «show» k =>
      cases k with
      | inl k => exact side i (.inl (.inr (.run k.1 k.2.1 k.2.2.1 k.2.2.2))) trivial h
      | inr k => exact side i (seedsAt k) trivial fun v => h (v 0)
theorem wider_start : Many.Twin (V := Wided G) (V' := Below G) Wider (fun _ => none) fun _ => none := ⟨fun _ _ u => Many.heq_none (wider_pairs.type u), fun _ _ => rfl, fun _ _ => rfl⟩
theorem fair_wide {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) : ∀ d out : List (Seeded G), d.Nodup → d.map .inr ⊆ b.used →
    Many.Fair (fun _ _ => True) (fun _ _ => True) m (runOut p widing b.keys) ⟨d, out, []⟩ fun _ _ => True := by
  induction h with
  | ret => intros; trivial
  | draw _ ih => exact fun d o i j c u => ih c u d o i j
  | move u _ ih => exact fun d o i j => u.keys ▸ ih d o i fun _ c => u.used (j c)
  | @ask b a K u _ ih =>
    intro d o i j
    have grown {k : Seeded G} (u : .inr k ∈ b.used ∧ b.used.length ≤ m) :
        (MoulinMajority.Sealed.Many.grown d k).length ≤ m ∧ (MoulinMajority.Sealed.Many.grown d k).map .inr ⊆ b.used := by
      have sub : (MoulinMajority.Sealed.Many.grown d k).map .inr ⊆ b.used := fun _ v => by
        obtain ⟨a, w, rfl⟩ := List.mem_map.1 v
        exact (Many.mem_grown.1 w).elim (fun c => j (List.mem_map_of_mem c)) (· ▸ u.1)
      exact ⟨(List.length_map _).ge.trans ((((Many.grown_nodup i k).map Sum.inr_injective).subperm sub).length_le.trans u.2), sub⟩
    rw [runOut_ask]
    cases a with
    | cell | ask | seeds | pad | wider => exact ⟨trivial, fun y => ih _ d o i j⟩
    | run _ _ _ _ first => cases first <;> exact ⟨trivial, fun y => ih _ d o i j⟩
    | flow _ _ _ _ _ sure =>
      cases sure
      exacts [⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun y => ih _ d o i j⟩⟩⟩, ⟨trivial, fun _ => ⟨trivial, fun y => ih _ d o i j⟩⟩]
    | source => exact ⟨⟨nofun, (grown u).1⟩, fun y => ih y _ _ (Many.grown_nodup i _) (grown u).2⟩
    | wide => exact ⟨⟨nofun, (grown u).1, trivial, trivial⟩, fun y => ih y _ _ (Many.grown_nodup i _) (grown u).2⟩
    | «show» k => cases k <;> exact ⟨trivial, fun y => ih _ d o i j⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
