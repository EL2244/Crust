import MoulinHelped.Witness.Bytes.CtlGateBatch
noncomputable section
namespace MoulinHelped.ByteMove.Run.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf Does keyOf)

variable {tab : Wit.Tab kit} {h : Bytes → Dig} {pk : Sit → Bytes} {S : Script} {L : Low Below S.g h}

abbrev gbSeat (n : ℕ) (hn : n < 3) : Sit := ⟨n, hn⟩

theorem gb_three (sd : Sound tab L) (ky : Keys pk) (home : S.key.committee = 0) {ct w m}
    (R : Round S ct tab L pk 31 ∅ w m) :
    ∃ (l₀ l₁ l₂ : Link Tri) (y₀ y₁ y₂ : Bytes) (m₁ m₂ m₃ : Below),
      let w₁ : Wires Tri := { w with links := w.links ++ [l₀] }
      let w₂ : Wires Tri := { w₁ with links := w₁.links ++ [l₁] }
      let w₃ : Wires Tri := { w₂ with links := w₂.links ++ [l₂] }
      Wit.Answers kit tab ((w, m.1), m.2) (.start (gbSeat 0 (by decide)) (encode (gbParts S h pk))) (some y₀) ((w₁, m₁.1), m₁.2) ∧
      Wit.Answers kit tab ((w₁, m₁.1), m₁.2) (.start (gbSeat 1 (by decide)) (encode (gbParts S h pk))) (some y₁) ((w₂, m₂.1), m₂.2) ∧
      Wit.Answers kit tab ((w₂, m₂.1), m₂.2) (.start (gbSeat 2 (by decide)) (encode (gbParts S h pk))) (some y₂) ((w₃, m₃.1), m₃.2) ∧
      GbPost tab pk L 3 w₃ m₃ ∧ w.links.length = 3 ∧ (L.core m).1.runs.length = 3 ∧
      (L.core m₃).1 = (((L.core m).1.begun Task.plan (gbSeat 0 (by decide)) (gbT S)).begun Task.plan (gbSeat 1 (by decide)) (gbT S)).begun
        Task.plan (gbSeat 2 (by decide)) (gbT S) ∧ (L.core m₃).2 = (L.core m).2 ∧
      l₀.party = gbSeat 0 (by decide) ∧ l₀.task = gbT S ∧ l₀.parts = gbParts S h pk ∧ l₀.runBelow = .inl 3 ∧ l₀.first = 3 ∧ l₀.n = 0 ∧
      l₀.attempts = 0 ∧ l₀.start = 0 ∧ l₀.last = {} ∧ l₀.isOpen ∧ l₀.nonce.length = 64 ∧ (∀ x ∈ l₀.seeds, L.named m₃ x) ∧ l₀.fast = false ∧
      l₁.party = gbSeat 1 (by decide) ∧ l₁.nonce.length = 64 ∧ l₁.first = 4 ∧
      l₂.party = gbSeat 2 (by decide) ∧ l₂.nonce.length = 64 ∧ l₂.first = 5 ∧
      (y₀.take 64 = l₀.nonce ∧ y₀.length = 64 + (if gbSeat 0 (by decide) ∈ (gbT S).rounders then 192 * l₀.seeds.length else 0) ∧
        l₀.seeds.length = (if gbSeat 0 (by decide) ∈ (gbT S).rounders then 2 * (gbT S).attempts else 0)) ∧
      (y₁.take 64 = l₁.nonce ∧ y₁.length = 64 + (if gbSeat 1 (by decide) ∈ (gbT S).rounders then 192 * l₁.seeds.length else 0) ∧
        l₁.seeds.length = (if gbSeat 1 (by decide) ∈ (gbT S).rounders then 2 * (gbT S).attempts else 0)) ∧
      (y₂.take 64 = l₂.nonce ∧ y₂.length = 64 + (if gbSeat 2 (by decide) ∈ (gbT S).rounders then 192 * l₂.seeds.length else 0) ∧
        l₂.seeds.length = (if gbSeat 2 (by decide) ∈ (gbT S).rounders then 2 * (gbT S).attempts else 0)) := by
  have P0 := gb_post_zero R
  obtain ⟨y₀, l₀, m₁, a₀, P1, e01, e02, k0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r14, r15, b0, b0'⟩ :=
    gb_start_step sd ky home (by decide : 0 < 3) P0
  obtain ⟨y₁, l₁, m₂, a₁, P2, e11, e12, k1, q1, -, -, -, q5, -, -, -, -, -, q11, q14, -, b1, b1'⟩ := gb_start_step sd ky home (by decide : 1 < 3) P1
  obtain ⟨y₂, l₂, m₃, a₂, P3, e21, e22, k2, p1, -, -, -, p5, -, -, -, -, -, p11, p14, -, b2, b2'⟩ := gb_start_step sd ky home (by decide : 2 < 3) P2
  refine ⟨l₀, l₁, l₂, y₀, y₁, y₂, m₁, m₂, m₃, a₀, a₁, a₂, P3, P0.len, P0.runs, by rw [e21, e11, e01], by rw [e22, e12, e02],
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, fun x hx => k2.2 x (k1.2 x (r15.1 x hx)), r15.2,
    q1, q11, q5, p1, p11, p5, ⟨b0, b0', r14⟩, ⟨b1, b1', q14⟩, ⟨b2, b2', p14⟩⟩

abbrev gbCommon (S : Script) (ν : Sit → Bytes) : Bytes := commonOf (gbT S) (at' (gbT S) 0) (fun _ => {}) ν
abbrev gbPrivate (S : Script) : Bytes := privateOf (gbT S) (at' (gbT S) 0) (fun _ => {}) (fun _ _ => []) (gbSeat 0 (by decide))

end MoulinHelped.ByteMove.Run.OnBytes
