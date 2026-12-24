import Cost.Proof.Control.Data
import Cost.Proof.Table
import Rime.Counted.Proof.Library.Witness.KeysSize
import Rime.Counted.Proof.Library.Witness.KeysStock
import Rime.Counted.Witness.Statement
import Rime.Proof.Costs.Size
import Rime.Proof.KeyGeneration.ShellFourOps
open Cost Rime.Encoding Rime.Model
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace Rime.Counted.Witness
open Classical Finset Function Common Rime Cost.Val Cost.Circuit
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (Hash Coded Output Signs Replies Ans Sent Move)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size out_size)
variable {ρ : Row} {W₀ : World ρ.n} {k : Kit} {W : World ρ.n}

instance {n m : ℕ} : Faithful {S : Finset (Fin n) // S.card = m} := ⟨fun S S' e => by
  have : setNo S.1 = setNo S'.1 := num.inj e
  rw [setNo_map, setNo_map] at this
  exact Subtype.ext (map_injective _ (geomSum_injective le_rfl this))⟩
theorem faithful {α β : Type} [Data α] [Data β] [Faithful β] (f : α → β) (h : ∀ a, Data.code a = Data.code (f a)) (i : Injective f) :
    Faithful α := ⟨fun a b e => i (code_inj ((h a).symm.trans (e.trans (h b))))⟩
theorem same {α : Type} [Data α] [Faithful α] (a b : α) (e : Data.code a = Data.code b) : a = b := code_inj e
instance : Faithful FirstEntry := faithful (fun e => (e.nonce, e.coin, e.deals)) (fun _ => rfl) fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by cases e; rfl
instance : Faithful (Description (setting ρ (world W₀ k))) :=
  faithful (β := Bytes × (Fin ρ.n → B 2592)) (fun p => (p.name, p.keys)) (fun _ => rfl) fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl
instance : Faithful (SecondEntry (setting ρ (world W₀ k))) :=
  faithful (β := B 1568 × Key) (fun e => (e.ek, e.coin)) (fun _ => rfl) fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl
instance : Faithful (ThirdEntry (setting ρ (world W₀ k))) :=
  faithful (β := List Dig × Dig × List Dig × Option (B 2592) × Option (Dig × List Wide))
    (fun e => (e.tags, e.rootId, e.pairIds, e.sessionKey, e.images)) (fun _ => rfl) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by cases e; rfl
instance : Faithful (Public (setting ρ (world W₀ k))) :=
  faithful (β := Key × Dig × (Fin ρ.n → Dig × List Dig × Option (B 2592)) × List (Vec 6 Fq))
    (fun p => (p.rho, p.sid, p.ids, (pieceSets _).map p.img)) (fun _ => rfl) fun ⟨_, _, _, f⟩ ⟨_, _, _, f'⟩ e => by
    simp only [Prod.mk.injEq, List.map_inj_left] at e
    obtain ⟨rfl, rfl, rfl, h⟩ := e
    rw [show f = f' from funext fun C => h C (Keygen.Shell.Four.mem_parts C)]
instance : Faithful (Shake.Rec ρ (world W₀ k) Bytes) :=
  faithful (β := Dig × Public (setting ρ (world W₀ k)) × (Fin ρ.n → Box × Bytes)) (fun r => (r.V, r.pub, r.seals)) (fun _ => rfl)
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by cases e; rfl
instance : Faithful (Sent ρ (world W₀ k) Bytes) := ⟨by
  rintro (a | a | ⟨a, b⟩ | a | ⟨a, b, c⟩) (a' | a' | ⟨a', b'⟩ | a' | ⟨a', b', c'⟩) e <;> first | (cases (pair.inj e).1; done) | skip
  · cases same (1, a) (1, a') e; rfl
  · cases same (2, a) (2, a') e; rfl
  · cases same (α := ℕ × ThirdEntry (setting ρ (world W₀ k)) × List (B 1568 × List Key)) (3, a, b) (3, a', b') e; rfl
  · cases same (4, a) (4, a') e; rfl
  · cases same (5, a, b, c) (5, a', b', c') e; rfl⟩
instance : Faithful (Shake.Reply ρ (world W₀ k) Bytes) := ⟨by
  rintro (a | a | ⟨a, b⟩ | a) (a' | a' | ⟨a', b'⟩ | a') e <;> first | (cases (pair.inj e).1; done) | skip
  · cases same (α := ℕ × (Fin ρ.n → FirstEntry)) (1, a) (1, a') e; rfl
  · cases same (α := ℕ × (Fin ρ.n → SecondEntry (setting ρ (world W₀ k)) × Bytes)) (2, a) (2, a') e; rfl
  · cases same (α := ℕ × (Fin ρ.n → ThirdEntry (setting ρ (world W₀ k))) × (Fin ρ.n → B 1568 × List Key)) (3, a, b) (3, a', b') e; rfl
  · cases same (α := ℕ × (Fin ρ.n → Option Seed)) (4, a) (4, a') e; rfl⟩
instance {t : ℕ} : Faithful (Wrap t) := inferInstanceAs (Faithful (Fin _ → ZMod (2 ^ Rime.bits t)))
instance : Faithful (Masked.Req ρ W) := ⟨by
  rintro (_ | ⟨a, b⟩ | ⟨a, b, c, d, f, g⟩ | ⟨a, b⟩) (_ | ⟨a', b'⟩ | ⟨a', b', c', d', f', g'⟩ | ⟨a', b'⟩) e <;>
    first | (cases (pair.inj e).1; done) | skip
  · rfl
  · cases same (1, a, b) (1, a', b') e; rfl
  · cases same (2, a, b, c, d, f, g) (2, a', b', c', d', f', g') e; rfl
  · cases same (3, a, b) (3, a', b') e; rfl⟩
instance : ∀ y : Masked.Req ρ W, Faithful y.Rep
  | .offer => inferInstanceAs (Faithful Dig) | .commit .. => inferInstanceAs (Faithful (Dig × Masked.Wraps ρ × Dig))
  | .reveal .. => inferInstanceAs (Faithful Seed) | .sign .. => inferInstanceAs (Faithful (Fin ρ.K → Option (Vec 5 Fq)))
instance : Faithful (Shake.Move ρ (world W₀ k) Bytes) := ⟨by
  rintro (a | a | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) (a' | a' | ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩) e <;>
    first | (cases (pair.inj e).1; done) | skip
  · cases same (0, a) (0, a') e; rfl
  · cases same (1, a) (1, a') e; rfl
  · cases same (2, a, b) (2, a', b') e; rfl
  · cases same (3, a, b) (3, a', b') e; rfl
  · cases same (4, a, b) (4, a', b') e; rfl
  · cases same (5, a, b) (5, a', b') e; rfl⟩
instance : ∀ y : Shake.Move ρ (world W₀ k) Bytes, Faithful y.Reply
  | .name _ => inferInstanceAs (Faithful Unit) | .start _ | .deliver .. => inferInstanceAs (Faithful (Option (Sent ρ (world W₀ k) Bytes)))
  | .recover .. => inferInstanceAs (Faithful Bool) | .ack .. => inferInstanceAs (Faithful (Option Bytes))
  | .request _ y => inferInstanceAs (Faithful (Option y.Rep))
instance : Faithful (Shake.Output ρ (world W₀ k) Bytes) :=
  faithful (fun f => (f.record, f.ctx, f.msg, f.sig)) (fun _ => rfl) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by cases e; rfl
instance : Faithful Use := ⟨by
  rintro (⟨a, b⟩ | b | ⟨a, b⟩ | b | b | b | b | b | b | ⟨a, b⟩) (⟨a', b'⟩ | b' | ⟨a', b'⟩ | b' | b' | b' | b' | b' | b' | ⟨a', b'⟩) e <;>
    first | (cases (pair.inj e).1; done) | skip
  all_goals first | (cases same (a, b) (a', b') (pair.inj e).2; rfl) | (cases same b b' (pair.inj e).2; rfl)⟩
instance : ∀ u : Use, Faithful u.Ans
  | .id .. => inferInstanceAs (Faithful Dig) | .mask .. => inferInstanceAs (Faithful (Fin 99 → Block))
  | .sd _ => inferInstanceAs (Faithful Seed) | .rnd _ => inferInstanceAs (Faithful Key)
  | .tag .. => inferInstanceAs (Faithful (B 80))
  | .coins _ => inferInstanceAs (Faithful (Fin 160 → B 8)) | .seeds _ => inferInstanceAs (Faithful (Fin 160 → Seed × Seed))
  | .nonce _ | .piece _ | .dither _ => inferInstanceAs (Faithful Strings)
theorem inj (α : Type) [Data α] [Faithful α] : Inj α := Faithful.inj
theorem apart : Apart := fun x =>
  ⟨⟨inj (Fin x.ρ.n → Option (B 2592)), inj _, fun _ => inj _, inj _⟩, ⟨inj _, inj _, fun _ => inj _, inj _⟩,
    ⟨inj _, inj _, inj _, inj _, inj _, fun _ => inj _, inj _, inj _, inj _, inj _⟩,
    inj _, inj _, inj _, inj _, inj _, inj _, inj _, inj _, inj _, inj _⟩

theorem b_size {n : ℕ} (d : B n) : (Data.code d).size = 8 * n + 2 := (bytes_size (List.ofFn d)).trans (by rw [List.length_ofFn])
theorem option_size {α : Type} [Data α] {n : ℕ} (o : Option α) (h : ∀ a ∈ o, (Data.code a).size ≤ n) : (Data.code o).size ≤ n + 3 := by
  cases o with
  | none => exact (show 1 ≤ n + 3 by omega)
  | some a => have := h a rfl; change _ + (Data.code a).size + 1 ≤ _; simp only [Val.size, Nat.size_one]; omega
theorem reach_le (x : Caps) (h : x.ρ ∈ Rime.rows) : x.L ≤ 642000 := by
  have a := Costs.parts_length (setting x.ρ x.W₀)
  have b := (by decide : ∀ ρ ∈ Rime.rows, 100 + 4448 * ρ.n.choose (ρ.t - 1) + 32 * ρ.n + 192 * Rime.bits ρ.t * (ρ.K + 4) ≤ 642000) _ h
  change (pieceSets (setting x.ρ x.W₀)).length ≤ x.ρ.n.choose (x.ρ.t - 1) at a
  change 100 + 4416 * (pieceSets (setting x.ρ x.W₀)).length + 32 * (x.ρ.n + (pieceSets (setting x.ρ x.W₀)).length) + 192 * Rime.bits x.ρ.t * (x.ρ.K + 4) ≤ _
  omega
theorem fits : Fits := fun x D H => by
  refine ⟨⟨fun i => (b_size i).le.trans (by norm_num), fun i => ?_, fun _ => (show 1 ≤ 2 ^ 18 by norm_num), fun i => ?_⟩, ?_,
    fun xi c m r => Cost.Met.Keys.leaves_up ((H.2.2.1.2 c m).1 xi r) fun _ h => h.trans (by norm_num),
    fun r => (option_size r fun a _ => (b_size a).le).trans (by norm_num), fun u => ?_, fun r => (out_size r).le.trans (by norm_num)⟩
  · change (Data.code i.1).size + ((Data.code i.2.1).size + (Data.code i.2.2).size + 1) + 1 ≤ _
    rw [b_size, b_size, b_size]; norm_num
  · have := mat_size i.1; have := vec_size i.2
    change (Data.code i.1).size + (Data.code i.2).size + 1 ≤ _; omega
  · rintro (z | z) r
    · exact (b_size (n := 1344) r).le.trans (by norm_num)
    · have := reach_le x H.1
      exact (b_size (n := x.L) r).le.trans (by omega)
  · cases u with
    | id => exact fun r => (b_size (n := 64) r).le.trans (by norm_num)
    | sd => exact fun r => (b_size (n := 48) r).le.trans (by norm_num)
    | rnd => exact fun r => (b_size (n := 32) r).le.trans (by norm_num)
    | tag => exact fun r => (b_size (n := 80) r).le.trans (by norm_num)
    | mask => exact fun r => (fun_size (n := 99) r fun i => (b_size (n := 136) (r i)).le).trans (by norm_num)
    | coins => exact fun r => (fun_size (n := 160) r fun i => (b_size (n := 8) (r i)).le).trans (by norm_num)
    | seeds => exact fun r => (fun_size (n := 160) (b := 773) r fun i => by
        change (Data.code (r i).1).size + (Data.code (r i).2).size + 1 ≤ _; rw [b_size, b_size]).trans (by norm_num)
    | nonce | piece | dither => exact fun r => (fun_size (n := 320) r fun i => (b_size (n := 136) (r i)).le).trans (by norm_num)
end Rime.Counted.Witness
