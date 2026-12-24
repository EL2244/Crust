import KeyMoves.Bytes.Witness.NetRows

/-! # The life of a key on bytes: the environment

Two committees of four, each with three honest places and one line of the network, which follows the steps. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
open KeyMoves.Witness (T₀ Opens Lie rings)
variable (P : Public)

/-- The places 7 and 8 belong to the network, for the epochs 0 and 1. -/
def wider (R : Rings T₀) : Frame T₀ := { small 9 16 (toy false false) with rings := fun _ => R, home := fun p => (⟨0, false⟩, if p < 7 then p / 4 else p - 7) }
def rogue (R : Rings T₀ := rings) : Rogue T₀ := let P' : Public := ⟨fun p => if p < 7 then P.ek p else 3000 + p, fun p => if p < 7 then P.vk p else 4000 + p⟩
  ⟨wider R, 7, P', picks F₀ P, fun
    | .val _ => 0
    | .str (.own u p n) => Fin.ofNat _ (1000 * p + 10 * n + u)
    | .str _ => Fin.ofNat _ 0
    | .coins .. => Fin.ofNat (2 ^ 256) 0
    | .kem (.link x) => (wider R).suite.enc (P'.ek x.host) (Fin.ofNat (2 ^ 256) (1000 * x.1 + 10 * x.2.1 + x.host))
    | .kem (.open p c) => (wider R).suite.dec (Fin.ofNat (2 ^ 256) (3000 + p)) c
    | .opens _ => none
    | .sign p d => stamp (4000 + p) (message d)
    | .check vk d σ => (wider R).suite.verify vk (message d) σ⟩
/-- The committee of epoch `e`, and its lines with their places. -/
def seats (e : ℕ) : List (ℕ × Place) := [(1, 4 * e), (2, 4 * e + 1), (3, 4 * e + 2), (4, 7 + e)]
def com (e : ℕ) : Com (On T₀) := ⟨⟨0, false⟩, e, (seats e).map fun j => some ((rogue P).P.ek j.2, (rogue P).P.vk j.2)⟩
abbrev good (e : ℕ) := (seats e).take 3
/-- The parties at these lines, where `n` lists the numbers of their runs. -/
def parties (new : Bool) (e : ℕ) (lines n : List ℕ) : List Party := (((seats e).filter (·.1 ∈ lines)).zip n).map fun j => ⟨⟨new, j.1.1⟩, j.1.2, j.2⟩

/-- The first committee enters, makes a whole set-up and generates the key `(5, 7)` on it. The network gets the point of its line. -/
def born : Net T₀ (Record × Genesis (On T₀)) := do
  let ρ := rogue P; let K := com P 0
  each ρ (seats 0) fun j => .enter j.2 K j.1
  let z ← setUp ρ K .whole K.all (parties false 0 [1, 2, 3, 4] [0, 0, 0, 0])
  let G ← firstKey ρ K z 1 (5, 7) [0, (3, 4)] [0, 1, 2, 7] [4]
  pure (z, G)
/-- The points and a bare load at the first committee. -/
def firstLoad (y : Record × Genesis (On T₀)) : Net T₀ Bool := do
  let ρ := rogue P; let K := com P 0
  let x ← points ρ y.2.kid (good 0)
  let a ← pieces ρ (F₀.design.forest K .whole K.all) (← bareLoad ρ K y.2 y.2.kid y.1.su (good 0)) (good 0)
  pure (decide (Lie F₀.design K x (5, 7)) && decide (Opens a (5, 7)))
/-- The key moves from the lines 1, 2 and 4 to the lines 1, 2 and 4 of the second committee, and line 3 repairs its row. -/
def moved (G : Genesis (On T₀)) (R : Rings T₀ := rings) (change : Cell T₀ := 0) : Net T₀ ℕ := do
  let ρ := rogue P R; let K := com P 1
  each ρ (seats 1) fun j => .enter j.2 K j.1
  each ρ (seats 1) fun j => .takeGenesis j.2
  let s ← reshare ρ (com P 0) {1, 2, 4} G.kid K {1, 2, 4} {1, 2} 1 (parties false 0 [1, 2, 4] [1, 1, 1]) (parties true 1 [1, 2, 4] [0, 0, 0]) change
  let R ← digest (.sheet s)
  refuse (.point 6 R)
  askOne ρ 6 0 3 K 1 4 R 1; askOne ρ 6 1 3 K 2 5 R 1
  let _ ← pass ρ (.mend 6 s {1, 2} {1, 2})
  pure R
/-- A bare and a padded load on a whole set-up of the second committee, and a padded load on an own set-up of three lines. -/
def loaded (G : Genesis (On T₀)) (R : ℕ) : Net T₀ Bool := do
  let ρ := rogue P; let K := com P 1
  let z ← setUp ρ K .whole K.all (parties false 1 [1, 2, 3, 4] [2, 2, 2, 1])
  let a ← pieces ρ (F₀.design.forest K .whole K.all) (← bareLoad ρ K G R z.su (good 1)) (good 1)
  let b ← pieces ρ (F₀.design.forest K .whole K.all) (← paddedLoad ρ K G R z.su (good 1)) (good 1)
  let z ← setUp ρ K .own {1, 2, 3} (parties false 1 [1, 2, 3] [4, 4, 4])
  let c ← pieces ρ (F₀.design.forest K .own {1, 2, 3}) (← paddedLoad ρ K G R z.su (good 1)) (good 1)
  pure (decide (∀ x ∈ [a, b, c], Opens x (5, 7)))
/-- The second committee votes. Each place of the first one files three claims and erases, and then its point can no longer be read. -/
def handOver (G : Genesis (On T₀)) (R : ℕ) : Net T₀ Bool := do
  let ρ := rogue P; let K := com P 1
  each ρ [some (K, K), none] (.grow K.setting)
  [(0, 2), (1, 2), (2, 1)].forM fun y => do
    let _ ← pass ρ (.see y.1 2)
    (good 1).forM fun j => askOne ρ y.1 (y.2 + j.1 - 1) 0 K j.1 j.2 R 1
    let _ ← pass ρ (.erase y.1 K R {1, 2, 3})
  refuse (.point 0 G.kid)
  pure (Lie F₀.design K (← points ρ R (good 1)) (5, 7))
/-- Reads of the signer on a set-up. A signature passes the test of a judge and another string does not. A shown seed gives the stream that the signer reads. -/
def reads (su : ℕ) : Net T₀ Bool := do
  let ρ := rogue P; let K := com P 0; let w : Word (On T₀) := .claim K 1 (.other 5) 9
  let σ ← shown (pass ρ (.sign 0 5 9)); let _ ← move (.check K 1 w σ)
  let bad ← (do let _ ← move (.check K 1 w (σ + 1)); pure true) <|> pure false
  let seed ← shown (pass ρ (.showSeed 0 su {2})); refuse (.showSeed 0 su {4})
  let v ← move (.val seed (← digest (.seed su {2} (.other 3))))
  each ρ [.link 0 su 2 0, .link 0 su 4 0, .stream 0 su {4} (.other 3)] id
  pure (!bad && decide ((← pass ρ (.stream 0 su {2} (.other 3))).1.map (·.1) = v.1.map (·.1)))
/-- Disputes in the second committee. The network disputes a leaf toward its line and gets the coins, and place 4 disputes a false leaf. Three lines take
a task after a restart of one of them, one complains and one discloses. -/
def quarrel : Net T₀ Bool := do
  let ρ := rogue P; let K := com P 1; let v : Invite (On T₀) := .setup K .own {1, 4}
  let _ ← pass ρ (.restart 4)
  let o := (← pass ρ (.invite 4 v false)).2; let nc : Nonce := (0, o.headD 0)
  let d ← digest (.dispute v nc ⟨old 1, old 4, K.owner 4, ⟨0, .own (o.getD 1 0)⟩, .own (o.getD 2 0), .own (o.getD 3 0)⟩)
  refuse (.openCoins 4 9 (old 4))
  let coins ← shown (pass ρ (.openCoins 4 9 (old 4)) fun _ => stamp 4008 (message d))
  let x : Leaf (On T₀) := ⟨old 4, old 1, K.owner 1, ⟨0, .own 1⟩, .own 2, .own 3⟩; let d ← digest (.leaf v (0, 5) x)
  let σ ← shown (pass ρ (.hear 4 9 [(old 1, nc), (old 4, 0, 5)] fun _ => x) fun _ => stamp 4008 (message d))
  let _ ← move (.check K 1 (.dispute v (0, 5) x) σ)
  let who := parties false 1 [1, 2, 3] [10, 9, 9]
  let _ ← keyRun ρ (.setup K .own {1, 2, 3}) (.setup K .own {1, 2, 3}) who
  each ρ who fun y => .send y.p y.n
  pure (coins = o.getD 1 0 ∧ (← pass ρ (.complain 4 10 (old 2))).2.length = 1 ∧ (← pass ρ (.disclose 5 9)).2.length = 2)
/-- The whole course. It gives `true` if all steps pass and each read gives the key. -/
def life : Net T₀ Bool := do
  let y ← born P; let a ← firstLoad P y; let a' ← reads P y.1.su; let R ← moved P y.2; let b ← loaded P y.2 R; let c ← handOver P y.2 R
  pure (a && a' && b && c && (← quarrel P))
/-- The toy KEM hides nothing, so the network forms the tags of answers itself. The first committee files three false claims and erases. -/
def robbed : Net T₀ Unit := do
  let ρ := rogue P; let K := com P 1; let _ ← born P
  each ρ [some (K, K), none] (.grow K.setting)
  [0, 1, 2].forM fun p => do
    let _ ← pass ρ (.see p 2)
    [1, 2, 3].forM fun j => do
      let o := (← pass ρ (.ask p K j [])).2; let a : KeyMoves.Answer (On T₀) := ⟨[(K, 0, 1)], none, []⟩
      let d ← digest (.answer ⟨K, 0, [], (0, o.headD 0), ⟨0, .own (o.getD 1 0)⟩⟩ none a)
      let tag ← shown (move (.str (.mac (keyBits (toKey ((K.owner j).xor (o.getD 1 0)))) d)))
      let _ ← pass ρ (.file p j a) fun _ => tag
    let _ ← pass ρ (.erase p K 0 {1, 2, 3})
/-- The result of a network, or `none` after a refusal. -/
def Net.go {T : Sorts} {α : Type} (c : Net T α) : Prog (@Move T) (fun _ => @Answer T) (Option α) := (Prod.fst <$> c {}).run

section
variable {T : Sorts} (F : Frame T) (P : Public) (st : State (On T)) (σ : Setting (On T)) (G : Genesis (On T))
/-- The premises of `NotLost` on a state, and its conclusion. -/
def Standing : Prop := st.gens σ = some G ∧ G.first.setting = σ ∧ G.first.Ok F.design ∧ (∀ K ∈ voters G.first (st.chain σ), K.setting = σ) ∧
  ∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound P st F K j) ≤ K.f
@[inherit_doc Standing] def Kept : Prop := ∃ K, (K = G.first ∨ (σ, K) ∈ st.past.triggers ∧ K ∈ voters G.first (st.chain σ)) ∧
  (∀ j, ∀ p ∈ owner P F K j, Sound P st F K j → (st.place p).gone = false) ∧ ∃ R Q, Q ⊆ K.all ∧ K.f + 1 ≤ #Q ∧ ∀ j ∈ Q, Sound P st F K j ∧
    ∃ p ∈ owner P F K j, ∃ v, (st.place p).seat = some (K, j) ∧ (st.place p).Holds R G.key v
theorem lostCode_eq (C) (A : @Network T Unit) : lostCode (F := F) C A P =
    (fun r => ∃ σ G, Standing F P r.2.1 σ G ∧ ¬ Kept F P r.2.1 σ G) <$> (A P).serve (world (step P (C P))) ({}, 0) := by
  simp only [lostCode, Standing, Kept, and_assoc]; congr!
instance : Decidable (Standing F P st σ G) :=
  decidable_of_iff (st.gens σ = some G ∧ G.first.setting = σ ∧ G.first.Ok F.design ∧ (∀ K ∈ voters G.first (st.chain σ), K.setting = σ) ∧
    ∀ y ∈ (σ, G.first) :: st.past.triggers, y.1 = σ → #(y.2.all.filter fun j => ¬ Sound P st F y.2 j) ≤ y.2.f)
    (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h K hK => by convert h (σ, K) (by simpa using hK) rfl,
      fun h y hy e => by
        convert h y.2 (by subst e; rcases List.mem_cons.1 hy with e | e; exacts [.inl (congrArg Prod.snd e), .inr e])⟩))))
/-- Each committee has a sound place that has erased, or none of its honest places has taken a list. -/
abbrev Gone : Prop := ∀ y ∈ (σ, G.first) :: st.past.triggers,
  (∃ j ∈ y.2.all, ∃ p ∈ owner P F y.2 j, Sound P st F y.2 j ∧ (st.place p).gone = true) ∨ ∀ j ∈ y.2.all, ∀ p ∈ owner P F y.2 j, (st.place p).seat = none
theorem not_kept (h : Gone F P st σ G) : ¬ Kept F P st σ G := by
  rintro ⟨K, hK, h₁, R, Q, hQ, hf, h₂⟩
  rcases h (σ, K) (by rcases hK with e | e <;> simp [e]) with ⟨j, -, p, a, b, c⟩ | c
  · simp [h₁ j p a b] at c
  · obtain ⟨j, hj⟩ := card_pos.1 (Nat.succ_pos _ |>.trans_le hf)
    obtain ⟨-, p, a, -, e, -⟩ := h₂ j hj
    simp [c j (hQ hj) p a] at e
end

end KeyMoves.Bytes.Witness
