import SeedEngine.Proof.Game.ToIdealParsed
/-! The calls that the simulator makes for one call of the environment. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

namespace Count
section Steps
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool}

theorem calls_then {p : Prog Q R α} {f : α → Prog Q R β} {m : ℕ} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o m) :
    (p >>= f).Calls o m := hp.bind_le hf (by omega)

theorem calls_last {p : Prog Q R α} {f : α → Prog Q R β} {m : ℕ} (hp : p.Calls o m) (hf : ∀ a, (f a).Calls o 0) :
    (p >>= f).Calls o m := hp.bind_le hf (by omega)

theorem parts_mono {a b : ℕ} (h : a ≤ b) : parts a ≤ parts b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

variable {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)} {k : ℕ}

theorem calls_grow (hk : ∀ z, (ask z).Calls o k) (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)}
    (hp : ∀ i z, (part i z).Calls o 0) (n : ℕ) : (grow ask g j part n).Calls o (n * k) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [grow]
    exact ih.bind_le (b := k) (fun _ => calls_then (hp _ _) fun _ => calls_last (hk _) fun _ => trivial) (by rw [Nat.succ_mul])

theorem calls_trees (hk : ∀ z, (ask z).Calls o k) (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H)
    (hl : ∀ j ∈ l, P.layers j ≤ G.deep) : (trees ask P g m l).Calls o (l.length * parts G.deep * k) := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    rw [trees]
    refine (calls_grow hk g j (fun _ _ => Prog.Calls.pure _ _) _).bind_le (b := l.length * parts G.deep * k)
      (fun _ => calls_last (ih fun i hi => hl i (List.mem_cons_of_mem _ hi)) fun _ => trivial) ?_
    have := Nat.mul_le_mul_right k (parts_mono (hl j List.mem_cons_self))
    rw [List.length_cons, Nat.succ_mul, Nat.add_mul]
    omega

theorem calls_advance (hk : ∀ z, (ask z).Calls o k) {P : G.Program} (hP : ∀ j ∈ P.dealers, P.layers j ≤ G.deep) (j : G.H)
    (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance ask X P j v sent e).Calls o (k + (k + Fintype.card G.H * parts G.deep * k)) := by
  have ht (g m) : (trees ask P g m P.dealers.toList).Calls o (Fintype.card G.H * parts G.deep * k) :=
    (calls_trees hk P g m _ fun i hi => hP i (mem_toList.1 hi)).mono (by
      rw [length_toList]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_univ _)))
  unfold advance
  dsimp only
  split
  · trivial
  · split
    · trivial
    · refine (hk _).bind fun a => ?_
      split
      · refine (hk _).map.bind fun _ => ?_
        split
        · exact calls_last (ht _ _) fun _ => trivial
        · trivial
      · split
        · refine (hk _).map.bind fun _ => ?_
          split
          · exact calls_last (ht _ _) fun _ => trivial
          · trivial
        · rw [pure_bind]
          split
          · exact calls_last ((ht _ _).mono (Nat.le_add_left _ _)) fun _ => trivial
          · trivial
end Steps

/-- Marks calls of the hash by the adversary. -/
def hashes : G.Adv → Bool
  | .hash _ => true
  | _ => false

/-- Marks the calls `u` of honest parties, and calls of the hash by the adversary if `b` holds. -/
def marks (b : Bool) (u : G.User → Bool) : Ext G → Bool
  | .inl (.inl c) => u c
  | .inl (.inr c) => b && hashes c
  | .inr _ => false

variable {b : Bool} {u : G.User → Bool}

theorem calls_plain {α : Type} {p : G.Acts α} (hp : p.Calls hashes 0) : (plain p).Calls (marks b u) 0 :=
  Prog.Calls.via (o' := marks b u) (g := adv) (k := 1) (fun c => (Prog.Calls.call _).mono (by
    show (b && hashes c).toNat ≤ 1 * (hashes c).toNat
    cases hashes c <;> simp [Bool.toNat_le])) hp

theorem calls_adv {c : G.Adv} (h : hashes c = false) : (adv c).Calls (marks b u) 0 :=
  Prog.Calls.call_zero (by simp [marks, h]) _

theorem calls_help (c : Help G) : (help c).Calls (marks b u) 0 := Prog.Calls.call_zero rfl _

theorem calls_hash (z : G.Hash) : (adv (.hash z)).Calls (marks b u) b.toNat :=
  (Prog.Calls.call _).mono (by simp [marks, hashes])

theorem calls_fails (s : G.Sim) (i : G.H) (n : ℕ) : (fails s i n).Calls hashes 0 := (Prog.Calls.call_zero rfl _).map

theorem calls_spoils₀ (N : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (spoils₀ N P t rid T).Calls (marks b u) 0 := by
  unfold spoils₀
  split
  · refine calls_then (calls_adv rfl) fun o => ?_
    rcases o with _ | ⟨rest, car, priv⟩
    · trivial
    · dsimp only
      split
      · exact (calls_help _).map
      · trivial
  · trivial

theorem calls_follows₀ (P : G.Program) (v : G.View) (T : G.Track) : (follows₀ P v T).Calls (marks b u) 0 := by
  unfold follows₀
  dsimp only
  split
  · refine calls_then (calls_adv rfl) fun _ => calls_then (calls_help _) fun _ => calls_then (by trivial) fun _ => ?_
    split
    · exact calls_then (calls_adv rfl) fun _ => trivial
    · trivial
  · refine calls_then (by trivial) fun _ => ?_
    split
    · exact calls_then (calls_adv rfl) fun _ => trivial
    · trivial

theorem calls_sendsRound₀ (s : G.Sim) (j : G.H) (n : ℕ) {L : G.Copy}
    (hP : ∀ j ∈ L.req.prog.dealers, L.req.prog.layers j ≤ G.deep) (T : G.Track) :
    (sendsRound₀ s j n L T).Calls (marks b u) (parts G.deep * b.toNat) := by
  unfold sendsRound₀
  refine calls_then (calls_adv rfl) fun _ => calls_then (calls_adv rfl) fun _ => calls_then (calls_help _) fun _ =>
    Prog.Calls.sample_bind fun _ => calls_then (calls_adv rfl) fun _ =>
    calls_last ((calls_grow calls_hash _ _ (fun _ _ => Prog.Calls.ite (Prog.Calls.pure _ _) (calls_help _).map) _).mono ?_) fun _ => trivial
  refine Nat.mul_le_mul_right _ ?_
  split
  · next h => exact parts_mono (hP j h.2)
  · exact Nat.zero_le _

theorem calls_sends₀ (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) {L : G.Copy}
    (hP : ∀ j ∈ L.req.prog.dealers, L.req.prog.layers j ≤ G.deep) (T : G.Track) :
    (sends₀ X N s j n L T).Calls (marks b u) (parts G.deep * b.toNat) := by
  unfold sends₀
  split
  · exact calls_last (calls_sendsRound₀ s j n hP T) fun _ => trivial
  · next h =>
    refine (calls_plain ?_).mono (Nat.zero_le _)
    unfold sends
    dsimp only
    split
    · next h₁ =>
      split
      · next h₂ => exact absurd ⟨h₁, h₂⟩ h
      · trivial
    · exact calls_then (Prog.Calls.call_zero rfl _) fun _ => calls_then (Prog.Calls.call_zero rfl _) fun _ =>
        Prog.Calls.sample_bind fun _ => trivial

theorem layers_le (hX : X.Ok M) {y : G.Request} (h : ∃ x, X.parse x = some y) : ∀ j ∈ y.prog.dealers, y.prog.layers j ≤ G.deep :=
  fun j hj => ((hX.good _ _ h.choose_spec).1.shape.dealers j hj).2.2.1

theorem calls_join (hX : X.Ok M) {s : G.Sim} (hs : Parsed X s) (i : G.H) (n : ℕ) (y : G.Mac) :
    (simulator₀ X M (.join i n y) s).Calls (marks b u) (parts G.deep * b.toNat) := by
  rw [simulator₀]
  split
  · next L hL =>
    split
    · split
      · exact calls_then (calls_adv rfl) fun _ => calls_sends₀ _ _ _ _ (layers_le hX (hs _ _ _ (.inl hL))) _
      · exact (calls_plain (calls_fails ..)).map.mono (Nat.zero_le _)
    · trivial
  · trivial

theorem calls_reply (hX : X.Ok M) {s : G.Sim} (hs : Parsed X s) (i : G.H) (n : ℕ) (e : G.Str) :
    (simulator₀ X M (.reply i n e) s).Calls (marks b u) ((2 + (Fintype.card G.H + 1) * parts G.deep) * b.toNat) := by
  rw [simulator₀]
  split
  · next L hL =>
    have hP := layers_le hX (hs _ _ _ (.inr hL))
    split
    · split
      · refine (calls_advance calls_hash hP _ _ _ _).bind_le (b := parts G.deep * b.toNat) (fun o => ?_) (le_of_eq (by ring))
        cases o with
        | none => exact (calls_plain (calls_fails ..)).map.mono (Nat.zero_le _)
        | some v =>
          dsimp only
          split
          · exact calls_then (calls_then (calls_follows₀ ..) fun _ => calls_spoils₀ ..) fun _ =>
              calls_sends₀ (L := { L with view := v }) _ _ _ _ hP _
          · exact calls_then trivial fun _ => calls_sends₀ (L := { L with view := v }) _ _ _ _ hP _
      · exact (calls_plain (calls_fails ..)).map.mono (Nat.zero_le _)
    · trivial
  · trivial

theorem calls_started (s : G.Sim) (i : G.H) (n : ℕ) (x : G.Name) (rid : G.Dg) :
    (simulator X M (.started i n x rid) s).Calls hashes 0 := by
  rw [simulator]
  split
  · trivial
  · exact Prog.Calls.sample_bind fun _ => trivial

theorem calls_aside (s : G.Sim) (i : G.H) (n : ℕ) (p : G.Place) (y) : (simulator X M (.aside i n p y) s).Calls hashes 0 := by
  rw [simulator]
  split
  · split
    · trivial
    · exact (calls_fails ..).map
  · trivial

theorem calls_verdict (s : G.Sim) (i : G.H) (n : ℕ) (y : G.Ver) : (simulator X M (.verdict i n y) s).Calls hashes 0 := by
  rw [simulator]
  split
  · split
    · refine calls_then (Prog.Calls.call_zero rfl _) fun _ => ?_
      split
      · exact calls_then (Prog.Calls.call_zero rfl _) fun _ => trivial
      · exact (calls_fails ..).map
    · trivial
  · trivial

theorem calls_acts {α : Type} {p : G.Acts α} (hp : p.Calls hashes 0) :
    ((acts p).via fun d => (call (Sum.inl d) : Plays G _)).Calls (marks b u) 0 := by
  have := calls_plain (b := b) (u := u) hp
  unfold acts
  rw [via_via]
  exact this

/-- The marked calls for one call of the environment. -/
def cost (G : Setting) (b : Bool) (u : G.User → Bool) : G.Call → ℕ
  | .hash _ => b.toNat
  | .store k l v y => (u (.store k l v y)).toNat
  | .draw i => (u (.draw i)).toNat
  | .start i x p => (u (.start i x p)).toNat
  | .join i n _ y => (u (.give i n y)).toNat + (2 + (Fintype.card G.H + 1) * parts G.deep) * b.toNat
  | .reply i n _ y => (u (.give i n fun _ => y)).toNat + (2 + (Fintype.card G.H + 1) * parts G.deep) * b.toNat
  | .result i n => (u (.result i n)).toNat
  | .peek i n l => (u (.peek i n l)).toNat
  | _ => 0

theorem calls_front₀ (hX : X.Ok M) (c : G.Call) {s : G.Sim} (hs : Parsed X s) :
    (front₀ X M c s).Calls (marks b u) (cost G b u c) := by
  cases c with
  | hash z => exact ⟨by simp [marks, hashes, cost], fun _ => trivial⟩
  | fix k =>
    exact calls_then (calls_plain (Prog.Calls.call_zero rfl _).map) fun _ => calls_then (calls_help _) fun _ => trivial
  | store k l v y => exact ⟨le_rfl, fun _ => trivial⟩
  | draw i => exact ⟨le_rfl, fun _ => trivial⟩
  | result i n => exact ⟨le_rfl, fun _ => trivial⟩
  | peek i n l => exact ⟨le_rfl, fun _ => trivial⟩
  | start i x priv =>
    refine ⟨le_rfl, fun a => Prog.Calls.mono ?_ (Nat.zero_le _)⟩
    rcases a with _ | ⟨rid, n⟩
    · trivial
    · have := (calls_acts (b := b) (u := u) (calls_started (X := X) (M := M) s i n x rid)).map
        (f := fun o => ((some (rid, o.1) : Option (G.Dg × (G.H → G.Mac))), o.2))
      rw [← via_map] at this
      exact this
  | join i n y e =>
    exact (Prog.Calls.call _).bind fun _ => (calls_join hX hs i n y).mono (Nat.mul_le_mul_right _ (by nlinarith))
  | reply i n y e => exact (Prog.Calls.call _).bind fun _ => calls_reply hX hs i n y
  | aside i n p y => exact calls_acts (calls_aside ..)
  | verdict i n y => exact calls_acts (calls_verdict ..)
end Count

end SeedEngine.Proof.Game
