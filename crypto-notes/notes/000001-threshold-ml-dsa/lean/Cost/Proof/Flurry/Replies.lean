import Cost.Proof.Flurry.Ideal
import Cost.Proof.Range.Program
import Cost.Proof.Control.Size
/-! # Moves within the caps, their replies and their charges -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
variable {F : Form} {G : Setting} {w : ℕ}

/-- The marker of moves that the caps rule out. -/
def bad (x : Caps) (y : Step F) : Bool := !y.isHash && ¬ (Brief x.W y ∧ Neat y)
theorem fits {x : Caps} {y : Step F} (h : ¬ y.isHash) (e : bad x y = false) : Brief x.W y ∧ Neat y := by simpa [bad, h] using e
theorem untagged_inj {α : Type} [Data α] [Faithful α] (h : ∀ a : α, code a ≠ num 0) : Injective (untagged (α := α)).code
  | none, none, _ => rfl | none, some b, e => absurd e.symm (h b) | some a, none, e => absurd e (h a) | some _, some _, e => congrArg some (code_inj e)
theorem octets_ne {n : ℕ} (x : Fin n → Fin 256) : code x ≠ num 0 := fun e => by
  have := num.inj e
  rw [Nat.ofDigits_append] at this
  simp at this
theorem row_ne {n : ℕ} {α : Type} [Data α] (h : 0 < n) (x : Fin n → α) : code (List.ofFn x) ≠ num 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.ofFn_succ]; nofun
theorem answer_ne (h : 0 < G.N) : ∀ (x : GIn G) (v : x.Ans), code v ≠ num 0
  | .commit .., _ => nofun | .key _, v | .bind .., v | .pair _ (.keep ..), v | .pair _ (.tag ..), v | .pair _ (.key ..), v => octets_ne v
  | .turn _, v | .spin .., v => row_ne h v | .pair _ (.deal ..), v | .pair _ (.mask ..), v => row_ne (by decide) v
instance : Faithful (Start F) := inferInstanceAs (Faithful ((Rho × Mat) × (Fin F.N → Instance) × (Fin F.N → Bytes)))
instance : ∀ z : Own G, Nonempty z.Ans
  | .g (.commit ..) | .g (.key _) | .g (.turn _) | .g (.spin ..) | .g (.bind ..) | .pad .. => inferInstance
  | .g (.pair _ x) | .hidden _ _ x => by cases x <;> infer_instance
variable [hF : Fine F]
theorem parties : 0 < F.N ∧ F.N ≤ 128 := by have := hF.out; unfold Form.Ok at this; omega
theorem reply_inj (x : Caps) : ∀ y : Step F, bad x y = false → Injective (code (α := y.Reply))
  | .core (.h _), _ => untagged_inj octets_ne | .core (.g z), _ => untagged_inj (answer_ne parties.1 z)
  | .core .peek, e => (fits (by simp [Move.isHash, Call.isHash]) e).2.elim
  | .core (.name ..), _ | .core (.check ..), _ | .core (.vouch _), _ | .join .., _ => Faithful.inj (α := Option Unit)
  | .core (.offer ..), _ => Faithful.inj (α := Option ((Dig × Cover) × (Party F.G → Share))) | .core (.open ..), _ | .core (.reveal ..), _ => Faithful.inj (α := Option Seed)
  | .core (.agree ..), _ | .core (.finish ..), _ | .core (.give ..), _ => Faithful.inj (α := Option Tag) | .core (.commit _), _ => Faithful.inj (α := Option (Dig × Cover))
  | .core (.answer ..), _ => Faithful.inj (α := Option (Option Share × Dig)) | .core (.enter ..), _ => Faithful.inj (α := Option Dig)
  | .core (.take ..), _ => Faithful.inj (α := Option (Fin 128 → ℕ)) | .list .., _ => Faithful.inj (α := Option (Party F.G → Party F.G → Option (Bytes × Option Sig)))
  | .vouch _, _ | .other .., _ => Faithful.inj (α := Option (Option Sig))
theorem answer_size : ∀ (z : Own F.G) (r : z.Ans), (code r).size ≤ 2 ^ 17
  | .g (.commit ..), r => by have := Nilas.dig_size r.1; have := cover_size r.2; change (code r.1).size + (code r.2).size + 1 ≤ _; omega
  | .g (.key _), r | .g (.bind ..), r => (Nilas.dig_size r).trans (by decide) | .pad .., r => (cover_size r).trans (by decide)
  | .g (.turn _), r | .g (.spin ..), r => (Nilas.size_fn (f := r) (b := 10) fun i => Nilas.size_nat (k := 9) (ZMod.val_lt (r i))).trans (by
      have := (parties (F := F)).2; change F.N * (10 + 1) + 1 ≤ 2 ^ 17; omega)
  | .g (.pair _ (.keep ..)), r | .g (.pair _ (.tag ..)), r | .g (.pair _ (.key ..)), r | .hidden _ _ (.keep ..), r | .hidden _ _ (.tag ..), r | .hidden _ _ (.key ..), r => (Cost.Small.out r).trans (by decide +kernel)
  | .g (.pair _ (.deal ..)), r | .g (.pair _ (.mask ..)), r | .hidden _ _ (.deal ..), r | .hidden _ _ (.mask ..), r => (Cost.Small.out (α := Vec 5 Fq) r).trans (by decide +kernel)
theorem same_of_close' {β : Type} {p p' : Prog _ (Plain F.G) β} (h : Cost.Close (2 ^ 17) 0 p p') : Ladder.Same p p' :=
  same_of_close (O := { Z := Own F.G, V := Own.Ans, query_inj := Faithful.inj, answer_inj := fun _ => Faithful.inj, ρ := 2 ^ 17, g := 0, hash_fits := by decide, fits := answer_size }) h
omit hF in
theorem out_parts (o : Output F.G (stock F.L) w) : o.f.m ≤ (code o).size := by
  have := (many_of_code (List.ofFn o.f.sig) le_rfl).2
  rw [List.length_ofFn] at this
  change _ ≤ _ + (_ + (_ + ((code (List.ofFn o.f.sig)).size + _ + 1) + 1) + 1) + 1; omega
theorem brief_size {W : ℕ} : ∀ y : Step F, Brief W y → Neat y → (code y).size ≤ (F.N + 1) * W + 2 ^ 26
  | .core _, h, _ | .vouch _, h, _ | .other .., h, _ => le_trans h (by rw [Nat.add_mul]; omega)
  | .list h vk ek, _, u => by
    have := (parties (F := F)).2; have := bytes_size h; have := u.1
    have : (code (α := Fin F.N → Instance) vk).size ≤ F.N * (2 ^ 18 + 1) + 1 := Nilas.size_fn fun i => size_instance _
    have : (code (α := Fin F.N → Bytes) ek).size ≤ F.N * (2 ^ 15 + 1) + 1 := Nilas.size_fn u.2
    have : Nat.size 16 = 5 := by decide
    change Nat.size 16 + 1 + ((code h).size + ((code (α := Fin F.N → Instance) vk).size + (code (α := Fin F.N → Bytes) ek).size + 1) + 1) + 1 ≤ _; omega
  | .join j c, h, u => by
    have := (parties (F := F)).2; have := party_size j
    have : (code (α := Fin F.N → Bytes × Sig) c).size ≤ F.N * (2 ^ 15 + W + 1 + 1) + 1 := Nilas.size_fn (b := 2 ^ 15 + W + 1) fun i => Nat.succ_le_succ (Nat.add_le_add (u i) (h i))
    have : Nat.size 17 = 5 := by decide
    rw [show F.N * (2 ^ 15 + W + 1 + 1) = F.N * W + F.N * (2 ^ 15 + 2) by ring] at *
    change Nat.size 17 + 1 + ((code j).size + (code (α := Fin F.N → Bytes × Sig) c).size + 1) + 1 ≤ _; rw [Nat.add_mul]; omega
/-- What `Counted.sound` asks of the adversary, for moves at `f`, attempts to fix the list at `C` more, and an output at `b`. -/
theorem capped_charged {A : Rival F w} {x : Caps} (h : Capped A x) {fee : Step F → ℕ} {out : Output F.G (stock F.L) w → ℕ} {f C b : ℕ}
    (hf : ∀ y : Step F, ¬ y.isHash → bad x y = false → fee y ≤ f + if isList y then C else 0) (ho : ∀ a, (code a).size ≤ x.o → 2 * out a ≤ b) (i) :
    Law.Calls (!·.isHash) (A i) x.qS ∧ Law.Calls (bad x) (A i) 0 ∧
      Charged Move.isHash (fun y => fee y + (code y).size) (fun a => 2 * out a) (A i) (x.qS * (f + ((F.N + 1) * x.W + 2 ^ 26)) + x.l * C + b) :=
  ⟨(h.2.1 i).1.law, (h.2.2 i).2.1, Nilas.charged_two (bad := bad x) (big := isList) (fun y hy hb => by
    have := hf y hy (by simpa using hb); have := brief_size y (fits hy (by simpa using hb)).1 (fits hy (by simpa using hb)).2; omega) ho (h.2.1 i).1 (h.2.2 i).1 (h.2.2 i).2.1 (h.2.2 i).2.2⟩
end Cost.Flurry
