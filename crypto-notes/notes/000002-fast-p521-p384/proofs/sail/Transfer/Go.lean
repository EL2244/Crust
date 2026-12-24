import Compose.Core
import NistP.GoSmall.Asm.Served
import NistP.GoSmall.Check.Calls
/-! # The statements on Go's units, on a processor -/
namespace Compose
open Isa Isa.Core Isa.X86 NistP.GoSmall NistP.GoSmall.Asm NistP.GoSmall.Trace

/-! ## Statements (trusted): those of Asm/Units.lean, Asm/Served.lean and Check/Calls.lean, without the observer -/

def PerformsOn (E : Cpu) (sym : Sym → W) (p : Program) (label : String) (A : Asm.Abi) (V : Vector) (m : ℕ) (unit : String) : Prop :=
  ∃ entry, p.labels.lookup label = some entry ∧ ∀ args t w s, V.task unit (fun _ => 0) args = some t → A.Entry (bare sym) p entry V.size w (args.map (.ofNat 64)) s →
    E s (bytes (A.Touches (bare sym) p t w (s.reg A.sp) args.length)) fun s' => A.Back s s' ∧ V.Does m unit args (word s.mem w) (word s'.mem w) ∧
      ∀ x, s'.mem x = s.mem x ∨ Among (s.reg A.sp - .ofNat 64 A.below) A.own x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x

def LooksOn (E : Cpu) (sym : Sym → W) (p : Program) (label : String) (A : Asm.Abi) (V : Vector) (m : ℕ) : Prop :=
  ∃ entry, p.labels.lookup label = some entry ∧ ∀ len off count nums c w τ δ args s, V.scan len off count nums = some c →
    let t : Task := ⟨[], c.junk ++ c.lanes.flatMap (·.1.cells), c.beside⟩
    let low := s.reg A.sp - .ofNat 64 A.below
    List.Forall₂ (fun (a : W) => fun | Slot.num n => a = .ofNat 64 n | .table o => a = τ + .ofNat 64 (8 * o) | .digits => a = δ | .unused => True) args c.slots →
    A.Entry (bare sym) p entry V.size w args s → τ.toNat + 8 * len ≤ 2 ^ 64 → δ.toNat + 2 * count + c.over ≤ 2 ^ 64 → τ.toNat % 8 = 0 →
    (∀ x ∈ [(τ, 8 * len), (δ, 2 * count)], Asm.Apart x.1 x.2 low A.below ∧ ∀ i, t.Near i → Asm.Apart x.1 x.2 (w + .ofNat 64 (8 * i)) 8) →
    E s (bytes fun e => A.Touches (bare sym) p t w (s.reg A.sp) args.length e ∨ e.isStore = false ∧ (Within τ (8 * len) e ∨ Within δ (2 * count + c.over) e)) fun s' =>
      A.Back s s' ∧ (∀ l ∈ A.cleared, s'.reg l = 0) ∧
      (∀ x ∈ c.lanes, let d := digitAt s.mem δ x.2.1 % 2 ^ 15; d / 2 < len / (2 * V.planes) → ∀ v, V.Holds m V.stored (V.entry ((List.range len).map (word s.mem τ)) 1 (d / 2) x.2.2) v →
        V.Holds m x.1.cls (x.1.cells.map (word s'.mem w)) (if x.2.2 = 1 ∧ d % 2 = 1 then -v else v)) ∧
      ∀ x, s'.mem x = s.mem x ∨ Among low A.own x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x

def ServesOn (E : Cpu) (sym : Sym → W) (p : Program) (label : String) (m : ℕ) (unit : String) : Prop :=
  ∃ entry, p.labels.lookup label = some entry ∧ ∀ ptrs nums t w s, wordTask unit ptrs nums = some t →
    Given (bare sym) p entry t.reach w (ptrs.map (fun i => w + .ofNat 64 (8 * i)) ++ nums.map (.ofNat 64)) s →
    E s (bytes (framedArm.Touches (bare sym) p t w (s.reg A64.spLoc) (ptrs.length + nums.length - 1))) fun s' => framedArm.Back s s' ∧ t.Made m (word s.mem w) (word s'.mem w) ∧
      ∀ x, s'.mem x = s.mem x ∨ Among (s.reg A64.spLoc - 32) 24 x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x

def MeetsOn (E : Cpu) (sym : Sym → W) (p : Program) (c : Contract) (R : List W → List W → Prop) : Prop :=
  ∃ f, ValidOn E sym p c f (fun _ => True) ∧ ∀ x, R x (f x)

/-! ## Proofs -/
variable {env : Env} {E : Cpu} {p : Program}

theorem within_byte {e : Event} (h : Within a n e) (hj : j < e.size) : Within a n ⟨0, e.addr + .ofNat 64 j, 1, e.isStore, []⟩ :=
  let ⟨o, x, y⟩ := h; ⟨o + j, by dsimp only; omega, by simp only [y, BitVec.ofNat_add, BitVec.add_assoc]⟩
theorem touches_byte {A : Asm.Abi} {e : Event} (h : A.Touches env p t w sp n e) (hj : j < e.size) : A.Touches (bare env.sym) p t w sp n ⟨0, e.addr + .ofNat 64 j, 1, e.isStore, []⟩ := by
  obtain z | ⟨a, i, d, b, c⟩ | h | ⟨a, h⟩ | ⟨i, k, a, b⟩ := h
  · omega
  · exact .inr (.inl ⟨a, i, d, b, within_byte c hj⟩)
  · exact .inr (.inr (.inl (within_byte h hj)))
  · refine .inr (.inr (.inr (.inl ⟨a, ?_⟩)))
    unfold Asm.Abi.Above at *; split_ifs at * <;> exact within_byte h hj
  · exact .inr (.inr (.inr (.inr ⟨i, k, within_byte a hj, b⟩)))

theorem Carries1.performs (h : Carries1 env E) (v : Performs env p l A V m u) : PerformsOn E env.sym p l A V m u :=
  v.imp fun _ v => ⟨v.1, fun a t w s e N => let ⟨_, v⟩ := v.2
    h _ _ _ fun u => let ⟨k, s', r, b, c, d, f⟩ := v a t w s u e ⟨N.1, N.2, N.3, N.4, N.5, N.6, N.7, N.8⟩; ⟨k, s', _, r, ⟨b, c, d⟩, fun e he _ => touches_byte (f e he)⟩⟩
theorem Carries1.looks (h : Carries1 env E) (v : Looks env p l A V m) : LooksOn E env.sym p l A V m :=
  v.imp fun _ v => ⟨v.1, fun a b c d e w τ δ x s f g N i j k n => let ⟨_, v⟩ := v.2
    h _ _ _ fun u => let ⟨k, s', r, b, c, d, f, z⟩ := v a b c d e w τ δ x s u f g ⟨N.1, N.2, N.3, N.4, N.5, N.6, N.7, N.8⟩ i j k n
      ⟨k, s', _, r, ⟨b, c, d, f⟩, fun e he _ hj => (z e he).imp (touches_byte · hj) fun q => ⟨q.1, q.2.imp (within_byte · hj) (within_byte · hj)⟩⟩⟩
theorem Carries1.serves (h : Carries1 env E) (v : Asm.Serves env p l m u) : ServesOn E env.sym p l m u :=
  v.imp fun _ v => ⟨v.1, fun a b t w s e N => let ⟨_, v⟩ := v.2
    h _ _ _ fun u => let ⟨k, s', r, b, c, d, f⟩ := v a b t w s u e ⟨N.1, N.2, N.3, N.4, N.5, N.6⟩; ⟨k, s', _, r, ⟨b, c, d⟩, fun e he _ => touches_byte (f e he)⟩⟩
theorem Carries1.meets (h : Carries1 env E) (v : Asm.Meets env p c R) : MeetsOn E env.sym p c R := v.imp fun _ v => ⟨h.valid v.1, v.2⟩

end Compose
