import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Proof.Service
/-! # The relay above the service: its answers to calls of oracles, and its moves -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
open Classical Common Common.Threshold Common.Hop Finset Moulin.Proof
open MoulinMajority.Adaptive.OnBytes (RingCall)
open MoulinMajority.Adaptive.OnBytes.Superposed.Beside (tally queried queried_silent plain_calls)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {pk : Party G → Bytes} {cx : ℕ → Bytes}

/-! ## The label of pair keys names halves alone -/
/-- The input is no call of the PRF at the label of pair keys. -/
def Off (f : Option Fun) : Prop := ∀ k y, f ≠ some (.prf k (label "pair") y)
theorem off_none : Off none := fun _ _ => nofun
theorem off_ite {c : Prop} {_ : Decidable c} {f g : Option Fun} (h : Off f) (h' : Off g) : Off (if c then f else g) := by split_ifs; exacts [h, h']
theorem off_map {γ : Type} {o : Option γ} {f : γ → Fun} (h : ∀ x, Off (some (f x))) : Off (o.map f) := by cases o; exacts [off_none, h _]
theorem off_hash {w l} : Off (some (hashIn w l)) := fun _ _ => nofun
theorem off_xof {w l} : Off (some (xofIn w l)) := fun _ _ => nofun
theorem off_prf {k w l} (h : label w ≠ label "pair" := by decide +kernel) : Off (some (prfIn k w l)) := fun _ _ e => h (Fun.prf.inj (Option.some.inj e)).2.1
theorem off_atom (a : Atom G) (h : ∀ k y, a ≠ .more (.half k y)) : Off (a.input T pk cx) := by
  rcases a with x | ⟨rk, n, u, b⟩ | _ | x | _ | _
  · cases x with
    | hash x => cases x <;> first | exact off_ite off_hash (off_ite off_hash off_none) | exact off_ite off_hash off_none | exact off_ite off_xof off_none | exact off_none
    | keyed k u =>
      rcases u with _ | ⟨n, th, _ | _⟩ | ⟨_ | _, _⟩
      exacts [off_map fun _ => off_prf, off_ite (off_map fun _ => off_prf) off_none, off_none, off_map fun _ => off_prf, off_map fun _ => off_prf]
    | draw => exact off_ite off_prf off_none
    | nonce => exact off_ite off_prf off_none
    | secret => exact off_ite off_prf off_none
    | seeds => exact off_ite off_prf off_none
    | bindKey => exact off_map fun _ => off_xof
    | streams => exact off_none
    | dither => exact off_none
    | _ => exact off_ite off_xof off_none
  · rcases n with ⟨_ | _, _ | _⟩
    exacts [off_ite (off_map fun _ => off_xof) off_none, off_none, off_none, off_none]
  · exact off_ite off_xof off_none
  · cases x with
    | half k y => exact (h k y rfl).elim
    | coins => exact off_ite off_prf off_none
    | source => exact off_xof
    | context => exact off_ite off_hash off_none
    | _ => exact off_none
  · exact off_xof
  · exact off_map fun _ => off_prf
theorem atom_pair {a : Atom G} {k y} (e : a.input T pk cx = some (.prf k (label "pair") y)) : a = .more (.half k y) := by
  by_cases h : ∃ k y, a = .more (.half k y)
  · obtain ⟨k', y', rfl⟩ := h
    cases e; rfl
  · exact (off_atom a (fun k y v => h ⟨k, y, v⟩) _ _ e).elim
theorem back_pair (k y : Bytes) : back T pk cx (pairAt k y) = below (.inr (.half k y)) := by
  have h : ∃ a : Atom G, a.input T pk cx = some (.prf k (label "pair") y) := ⟨.more (.half k y), rfl⟩
  refine (dif_pos h).trans ?_
  rw [atom_pair h.choose_spec]
  exact congrArg (Prog.ask _) (funext fun u => congrArg Prog.ret (funext fun j => by simp [ofBytes, nth]))
/-- All calls but those of halves. -/
def calm : Broad G → Bool | .inl (.inr (.half ..)) => false | _ => true
set_option maxRecDepth 20000 in
theorem back_other (z : Octet G) (ne : ∀ k y, z ≠ pairAt k y) : Law.Plain calm (back T pk cx z) 2 := by
  have one {c : Prop} {_ : Decidable c} {p q : Broads G (Octet.Ans G z)} (h : c → Law.Plain calm p 2) (h' : ¬ c → Law.Plain calm q 2) : Law.Plain calm (if c then p else q) 2 := by
    split_ifs with u; exacts [h u, h' u]
  rcases z with z | f | x | x
  · exact ⟨rfl, two_pos, fun _ => trivial⟩
  · by_cases h : ∃ a : Atom G, a.input T pk cx = some f
    · rw [show back T pk cx (.inr (.inl f)) = h.choose.answer f from dif_pos h]
      have e := h.choose_spec
      generalize h.choose = a at e
      rcases a with _ | _ | _ | (⟨k, y⟩ | _ | _ | _ | _ | _) | _ | _
      case more.half => cases e; exact (ne k y rfl).elim
      all_goals first | exact ⟨rfl, two_pos, fun _ => trivial⟩ | exact ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
    · rw [show back T pk cx (.inr (.inl f)) = string f from dif_neg h]; exact ⟨rfl, two_pos, fun _ => trivial⟩
  · cases x with
    | streams => exact ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩
    | _ => exact one (fun _ => ⟨rfl, two_pos, fun _ => trivial⟩) fun _ => ⟨rfl, two_pos, fun _ => trivial⟩
  · refine one (fun _ => ⟨rfl, two_pos, fun _ => trivial⟩) fun u => ⟨?_, two_pos, fun _ => trivial⟩
    cases x <;> first | rfl | exact (u (.inl rfl)).elim

/-! ## The shape -/
variable {W : Gear G}
/-- Calls of oracles other than halves. -/
def unkeyed : Threshold.Move (layered W) → Bool | .oracle (.inr (.half ..)) => false | x => x.isOracle
theorem plain_moved {p : Broads G β} {n} (h : Law.Plain calm p n) : Law.Plain (Sum.elim unkeyed fun _ => true) (p.via (asMove K)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact h
  | ask y k ih => rcases y with (y | (_ | _ | _ | _ | _ | _)) | z <;> first | exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩ | cases h.1
theorem plain_right {Q Z Z₀ : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} {p : Prog (Q ⊕ Z) (Two R V) β} {n} (h : Law.Plain Sum.isRight p n) :
    Law.Plain Sum.isRight (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact h
  | ask y k ih => rcases y with y | z; exacts [absurd h.1 (by simp), ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩]
theorem private_comp {I J I' Q Q' Q'' γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {L : Common.Layer I R α J R' β} {U : Common.Layer J R' β I' R'' γ} {o o' a k}
    (h : Law.Pointwise o (Sum.elim o' a) k L.host) (h' : Law.Pointwise o' Sum.isRight 1 U.host) : Law.Pointwise o Sum.isRight k (L.comp U).host := by
  refine Nat.mul_one k ▸ h.nest (k' := 1) ?_
  rintro (x | z) s hx
  · obtain ⟨f, pl, e⟩ := h' x s hx
    exact ⟨right f, plain_right pl, (congrArg right e).trans (right_map ..)⟩
  · exact ⟨.ask (.inr (.inl z)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem upper_other {fin : α → Seats W → X Bool} : Law.Pointwise unkeyed Sum.isRight 1 (upper W fin).host := by
  refine private_comp (o' := unkeyed) (a := fun _ => false) (fun x s h => ?_)
    (private_comp (o' := fun | .more (.half ..) => false | x => x.marked) (a := fun _ => false) (fun x s h => ?_) ?_)
  · cases x <;> first | exact ⟨.ask (.inl (.oracle _)) .ret, ⟨h, one_pos, fun _ => trivial⟩, rfl⟩ | cases h
  · rcases x with ((z | x) | x) | _ | _ | _ <;> try cases h
    exacts [⟨.ask (.inl (.ora z)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, ⟨.ask (.inl (.ask x)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩,
      ⟨.ask (.inl (.more x)) .ret, ⟨by cases x <;> exact h, one_pos, fun _ => trivial⟩, rfl⟩]
  · rintro (z | x | x | _ | _ | _ | _) s h <;> try cases h
    exacts [⟨Rung.ora z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, ⟨_, single_ask s x, rfl⟩, ⟨_, single_more s x (by rintro _ _ rfl; cases h), rfl⟩]
variable {fin : α → Seats (gear K G) → X Bool}
theorem above_shape : Shape (above T fin) where
  pair key y s := by
    show _ <$> ((relay T K G α).host (.oracle (pairAt key y)) s.1).serve _ s.2 = _
    rw [show (relay T K G α).host (.oracle (pairAt key y)) s.1 = (·, s.1) <$> (back T s.1.1 s.1.2.1 (pairAt key y)).via (asMove K) from rfl, back_pair]
    rfl
  other z s ne := private_comp (L := relay T K G α) (o := fun x => decide (x = .oracle z)) (fun x s e => by
    obtain rfl := of_decide_eq_true e
    exact ⟨_, plain_moved (back_other z ne), rfl⟩) upper_other _ s (decide_eq_true rfl)

/-! ## Moves -/
theorem moved_none (p : Broads G β) : Law.Calls (onBelow (!Threshold.Move.isOracle ·)) (p.via (asMove K)) 0 := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b
  | ask y k ih => rcases y with y | z <;> exact ⟨le_rfl, ih⟩
theorem relay_moves {A M} (hM : Common.Sends Threshold.Move.isOracle A M) :
    (relay T K G α).Own Threshold.Move.isOracle (onBelow (!Threshold.Move.isOracle ·)) A (M + G.n) := by
  refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).2.1 (fun _ m => m) _ ⟨fun i => Law.spends_of_calls (k := G.n * 1 + (G.n * 0 + 0)) ?_ (by omega) fun _ _ l => by omega,
    fun x s m u => Law.spends_of_calls (k := 1) ?_ (by omega) fun _ _ l => by omega, fun _ _ _ => trivial⟩
  · exact calls_add (calls_each fun j => ⟨le_rfl, fun _ => trivial⟩) fun _ => calls_add (calls_each fun j => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial
  · cases x with
    | oracle z => exact (u rfl).elim
    | step i run x =>
      refine calls_add (n := 0) (m := 1) ?_ fun _ => ⟨le_rfl, fun _ => trivial⟩
      cases x; exacts [trivial, Law.calls_map.2 (moved_none _)]
    | _ => exact ⟨le_rfl, fun _ => trivial⟩
theorem full_bytes (x : Threshold.Move (onBytes T K G)) (h : x.isOracle) : ∃ p : PMF x.Reply, ∀ r, r ∈ p.support := by
  rcases x with (z | f | x | x) | _ | _ | _ <;> try cases h
  exacts [full (W := gear K G) (.oracle (.inl (.inl z))) rfl, ⟨f.law, by cases f <;> exact PMF.mem_support_uniformOfFintype⟩, full (W := gear K G) (.oracle (.inl (.inr x))) rfl,
    full (W := gear K G) (.oracle (.inr x)) rfl]
/-- The reads of all code above the KEM, from those of the code below the relay. -/
theorem above_own {A M k n all} (hM : Common.Sends Threshold.Move.isOracle A M) (h : (relay T K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A k)
    (hU : ∀ B, Common.Sends Threshold.Move.isOracle B (M + G.n) → (upper (gear K G) fin).Own Threshold.Move.isOracle (tally all) B n) :
    (above T fin).Own Threshold.Move.isOracle (tally all) A (n + all.toNat * k) := by
  refine own_comp (ν := fun x h => (full_bytes x h).choose) (fun x h => (full_bytes x h).choose_spec)
    (μ := fun z => (full_bytes (T := T) (K := K) (.oracle (.inr z)) rfl).choose) (fun z => (full_bytes (.oracle (.inr z)) rfl).choose_spec) h (relay_moves hM) hU fun x s u => ?_
  obtain ⟨f, pl, e⟩ := upper_pointwise x s u
  exact ⟨f, by cases all; exacts [queried_silent pl, plain_calls pl], e⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
