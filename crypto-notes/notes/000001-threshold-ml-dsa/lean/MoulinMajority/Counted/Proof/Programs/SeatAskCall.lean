import Cost.Proof.SoundBase
import MoulinMajority.Counted.Proof.Programs.Port
import MoulinMajority.Counted.Proof.Programs.SeatNarrow
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {α γ δ : Type} {v w : Val} {a b m m' m'' n s β β' π : ℕ}
open Moulin.Proof.Box (Ora)
variable {φ : Fees}

instance : Solid (sized b : _root_.Cost.Rep Fun) := ⟨fun z _ h => h.1 ▸ by cases z <;> exact Val.noConfusion⟩
variable [Fair G]

instance {y : Fun} : AsksAt (secPort β φ) (SecretCall.ask y : SecretCall G) (secCall β (SecretCall.ask y : SecretCall G)) (2 ^ 14 + 7) φ.sec := ⟨fun w h => ⟨⟨w, rfl, h, by
    rw [h.1]; simp [Linking.Sec.isOra]⟩, size_tagged h.1 (.inr (Solid.out _ _ h.2)) (by decide) (Narrow'.out _ _ h.2), le_rfl⟩⟩
instance {y : Bytes} : AsksAt (secPort β φ) (SecretCall.hash y : SecretCall G) (secCall β (SecretCall.hash y : SecretCall G)) (big β + 7) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    rw [h.1]; simp [Linking.Sec.isOra]⟩, size_tagged h.1 (.inl (by decide)) (by decide) (Narrow'.out _ _ h.2), le_rfl⟩⟩
instance {y : Bytes} {i : ℕ} : AsksAt (secPort β φ) (SecretCall.hedge y i : SecretCall G) (secCall β (SecretCall.hedge y i : SecretCall G)) (β + β + 1 + 7) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    rw [h.1]; simp [Linking.Sec.isOra]⟩, size_tagged h.1 (.inl (by decide)) (by decide) (Narrow'.out _ _ h.2), le_rfl⟩⟩
instance  : AsksAt (secPort β φ) (SecretCall.source : SecretCall G) (secCall β (SecretCall.source : SecretCall G)) (8) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    rw [show w = _ from h]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    have e : w = _ := h; simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance  : AsksAt (secPort β φ) (SecretCall.nonce : SecretCall G) (secCall β (SecretCall.nonce : SecretCall G)) (8) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    rw [show w = _ from h]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    have e : w = _ := h; simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance  : AsksAt (secPort β φ) (SecretCall.seed : SecretCall G) (secCall β (SecretCall.seed : SecretCall G)) (8) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    rw [show w = _ from h]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    have e : w = _ := h; simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {y : Party G ⊕ Bytes} : AsksAt (secPort β φ) (SecretCall.enc y : SecretCall G) (secCall β (SecretCall.enc y : SecretCall G)) (2 ^ 14 + 7) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    rw [h.1]; simp [Linking.Sec.isOra]⟩, size_tagged h.1 (.inl (by decide)) (by decide) (Narrow'.out _ _ h.2), le_rfl⟩⟩
instance {j : Party G} {ct : Bytes} {i : ℕ} {x y : List Bytes} : AsksAt (secPort β φ) (SecretCall.pair j ct i x y : SecretCall G) (secCall β (SecretCall.pair j ct i x y : SecretCall G)) (2 * big β + 2 ^ 15) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, _, _, e, g0, g1, g2, g3⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, _, _, e, g0, g1, g2, g3⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1; have := Narrow'.out _ _ g2; have := Narrow'.out _ _ g3; have := seat_size j
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {j : Party G} {ct : Bytes} {y : List Bytes} : AsksAt (secPort β φ) (SecretCall.outside j ct y : SecretCall G) (secCall β (SecretCall.outside j ct y : SecretCall G)) (big β + 2 ^ 15) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, e, g0, g1⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, e, g0, g1⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1; have := seat_size j
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {y : List Bytes} : AsksAt (secPort β φ) (SecretCall.run i y : SecretCall G) (secCall β (SecretCall.run i y : SecretCall G)) (big β + 320) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, e, g0, g1⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, e, g0, g1⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {y : List Bytes} : AsksAt (secPort β φ) (SecretCall.tag i y : SecretCall G) (secCall β (SecretCall.tag i y : SecretCall G)) (big β + 320) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, e, g0, g1⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, e, g0, g1⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {y : List Bytes} {τ : Bytes} : AsksAt (secPort β φ) (SecretCall.check i y τ : SecretCall G) (secCall β (SecretCall.check i y τ : SecretCall G)) (big β + β + 320) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, _, e, g0, g1, g2⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, _, e, g0, g1, g2⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1; have := Narrow'.out _ _ g2
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {x : Bool} {y : List Bytes} : AsksAt (secPort β φ) (SecretCall.commitHash i x y : SecretCall G) (secCall β (SecretCall.commitHash i x y : SecretCall G)) (big β + 320) φ.ora := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, e, g0, g1⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, e, g0, g1⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1; have := Small.out (α := Bool) x
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {y : List Bytes} {x : Bool} : AsksAt (secPort β φ) (SecretCall.onlinePad i y x : SecretCall G) (secCall β (SecretCall.onlinePad i y x : SecretCall G)) (2 ^ 13) φ.sec := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, e, g0, g1⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, e, g0, g1⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1; have := Small.out (α := Bool) x
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {x : StreamId} : AsksAt (secPort β φ) (SecretCall.draws i x : SecretCall G) (secCall β (SecretCall.draws i x : SecretCall G)) (400) φ.sec := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, e, g0⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, e, g0⟩ := h; have := Narrow'.out _ _ g0; have := Small.out (α := StreamId) x
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {y : List Bytes} {x : Row} : AsksAt (secPort β φ) (SecretCall.dither i y x : SecretCall G) (secCall β (SecretCall.dither i y x : SecretCall G)) (2 ^ 13) φ.show := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, _, e, g0, g1, g2⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, _, e, g0, g1, g2⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1; have := Narrow'.out _ _ g2
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance  : AsksAt (secPort β φ) (SecretCall.wideMask : SecretCall G) (secCall β (SecretCall.wideMask : SecretCall G)) (8) φ.show := ⟨fun w h => ⟨⟨w, rfl, h, by
    rw [show w = _ from h]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    have e : w = _ := h; simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {y : List Disclosure} : AsksAt (secPort β φ) (SecretCall.disclose i y : SecretCall G) (secCall β (SecretCall.disclose i y : SecretCall G)) (2 ^ 38 + 320) φ.show := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, e, g0, g1⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, e, g0, g1, -⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩
instance {i : ℕ} {y : StreamId ⊕ List Bytes × Bool} : AsksAt (secPort β φ) (SecretCall.refused i y : SecretCall G) (secCall β (SecretCall.refused i y : SecretCall G)) (2 ^ 12 + 320) φ.sec := ⟨fun w h => ⟨⟨w, rfl, h, by
    obtain ⟨_, _, e, g0, g1⟩ := h; rw [e]; simp [tuple, Val.fst, Linking.Sec.isOra]⟩, by
    obtain ⟨_, _, e, g0, g1⟩ := h; have := Narrow'.out _ _ g0; have := Narrow'.out _ _ g1
    simp only [e, size_cons, size_end, size_num, tags]; omega, le_rfl⟩⟩

end MoulinMajority.Counted.Programs
