import MoulinTables.Witness.Engine.When.Book
import MoulinTables.Witness.Engine.Honest.MirrorSend

/-! # A message on own points is the message of `Wire/Game`, under any name -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Wire.Witness Wire.Clerk
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {key : Key} {V : Vault p} {g g₀ : (z : Wire.Table R) → z.Val} {j : p.Party} {m : Mine R} {nm : Name}

/-- The label names `nm` alone. -/
def UnderLabel (nm : Name) : Label p → Prop
  | .commit a => a = nm | .list l => UnderList nm l
  | .step v => UnderList nm v.list ∧ (v.steps.map (·.2)).sum ≤ 16
theorem position_under {v : View p} (h : UnderList nm v.list) (i : ℕ) :
    (position v i).attempt = (position v i).kit ∧ ((position v i).kit = nm ∨ (position v i).kit = 0) := by
  unfold position
  rw [List.getD_eq_getElem?_getD]
  cases e : v.list.positions[i]? with
  | none => exact ⟨rfl, .inr rfl⟩
  | some x => have := h.2 x (List.mem_of_getElem? e); exact ⟨this.1.trans this.2.symm, .inl this.2⟩
theorem starts_lt {s n : ℕ} {l : List ℕ} (h : n ∈ starts s l) : n < s + l.sum := by
  induction l generalizing s with
  | nil => simp [starts] at h
  | cons a l ih =>
    simp only [starts, List.mem_append] at h
    rw [List.sum_cons]
    rcases h with h | h
    · split_ifs at h <;> simp at h; omega
    · have := ih h; omega
theorem done_le (v : View p) : done v ≤ (v.steps.map (·.2)).sum :=
  ((List.dropLast_sublist v.steps).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem ofNat_val {n : ℕ} (h : n < 16) : (Fin.ofNat 16 n).val = n := Nat.mod_eq_of_lt h
theorem secrets_coin {v : View p} (c : v.list.coin = nm) : (secretsAt g (.step v)).1 = (g (.coinKeys nm) : CoinKeys R) := by subst c; rfl
theorem secrets_kit {v : View p} {n : ℕ} (hn : n < 16) : (secretsAt g (.step v)).2 (.ofNat 16 n) = (g (.kitKeys (position v n).kit) : KitKeys R) := by
  have a (x y : Name) (e : x = y) : (g (.kitKeys x) : KitKeys R) = g (.kitKeys y) := by subst e; rfl
  exact a _ _ (by rw [ofNat_val hn])
variable (h : HoldsAt C' key V g j m nm) (A : Mat) (chals : List Chal)
include h
theorem kept {v : View p} (z : UnderList nm v.list) (i : ℕ) : Kept C' key V g j m (position v i).kit := by
  rcases (position_under z i).2 with e | e <;> rw [e]
  exacts [h.here, h.zero]
theorem masked_eq {v : View p} (z : UnderList nm v.list) (i : ℕ) : m.masked chals v i = (Honest.bare A chals).masked C' v (values key V) i j := by
  have k := kept h z i
  simp only [Mine.masked, Setting.masked, Wire.masked, (position_under z i).1, k.test.1, k.test.2, h.key'.2, Honest.bare, Setting.attempt, Setting.kit]
  rfl
theorem response_eq {v : View p} (z : UnderList nm v.list) (i : ℕ) : m.response j chals v i = (Honest.bare (R := R) A chals).response C' v (values key V) i j := by
  funext t
  simp only [Mine.response, Setting.response, Wire.response, (position_under z i).1, h.key'.1, Honest.bare, Setting.attempt]
  refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun l hl => ?_)
  rw [(kept h z i).mask l s (mem_filter.1 hl).2.2]
  rfl
theorem accept_eq {v : View p} (z : UnderList nm v.list) (i : Fin 16) :
    m.accept (position v i).kit = ((Honest.bare A chals).kit v i).accept C' ((secretsAt g (.step v)).2 i) j := by
  simp only [Mine.accept, (kept h z i).seeds.2.2.1]
  rfl
theorem chain_eq {v : View p} (z : UnderLabel nm (.step v)) (i : Fin 16) : m.chain j v i = (Honest.bare A chals).chain C' v (secretsAt g (.step v)) i j := by
  have c : v.list.coin = nm := z.1.1
  simp only [Mine.chain, Setting.chain]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · rw [c, h.coin.2.2, secrets_coin c]; rfl
  · split_ifs
    · refine List.map_congr_left fun n hn => ?_
      have : n < 16 := by have := starts_lt hn; have := done_le v; have := z.2; unfold done at *; omega
      rw [(kept h z.1 n).seeds.2.2.2, secrets_kit this]; rfl
    · rfl
  · refine List.map_congr_left fun n hn => ?_
    have : n < 16 := (List.mem_range.1 hn).trans i.2
    rw [(kept h z.1 n).seeds.2.2.1, secrets_kit this]; rfl
theorem term_eq (y : Pair) {l : Label p} (z : UnderLabel nm l) (w : Finset p.Party → l.Msg R) :
    (l.gather j fun O => m.term j chals A y l O + w O) = l.gather j fun O => Wire.term C' (Honest.bare A chals) (values key V) y (secretsAt g l) j l O + w O := by
  cases l with
  | commit a => obtain rfl : a = nm := z; simp only [Mine.term, Wire.term, h.mask]; rfl
  | list l => simp only [Mine.term, Wire.term, z.1, h.coin.1]; rfl
  | step v =>
    have c : v.list.coin = nm := z.1.1
    simp only [Label.gather]
    refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext fun i => funext fun l => ?_))) <;> dsimp only <;>
      split_ifs with b <;> try rfl
    · simp only [Mine.term, Wire.term, secrets_coin c, c, h.coin.1, h.coin.2.1, Prod.fst_add, Pi.add_apply]; rfl
    · simp only [Mine.term, Wire.term, masked_eq h A chals z.1, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    · have : sent v < 16 := by have := done_le v; have := z.2; have := b.1; omega
      simp only [Mine.term, Wire.term, masked_eq h A chals z.1, fun n => (kept h z.1 n).seeds.2.1, secrets_kit this, Prod.fst_add, Prod.snd_add,
        Pi.add_apply]
      rfl
    · have k := kept h z.1 i
      simp only [Mine.term, Wire.term, Prod.snd_add, Pi.add_apply, k.bit, k.slot]
      simp only [k.seeds.1, secretsAt]
      rfl
theorem noise_eq : m.noise j nm = ({} : Named R).noise C' nm (V.nonces nm).x j := by
  simp only [Mine.noise, Named.noise, Named.share₁, Named.share₂, h.slot, h.nonce.1, h.nonce.2, Pi.zero_apply, add_zero]
/-- Under code that answers the streams and pads as `g` does, the message is a value. -/
theorem via_send {X Q : Type} {Y : X → Type} {B : Q → Type} {f : (x : X ⊕ Wire.Table R) → Prog Q B (Two Y Table.Val x)} (hf : ∀ z, f (.inr z) = pure (g₀ z))
    (a₁ : ∀ z, g₀ (.hash z) = g (.hash z)) (a₂ : ∀ l, g₀ (.pads l) = g (.pads l)) (y : Pair) {l : Label p} (z : UnderLabel nm l) (n : Toss) :
    (m.send (Y := Y) C j chals A y l).via f = pure (sentAt g C C' ⟨Honest.bare A chals, values key V, n, fun _ => y⟩ j l) := by
  have all {β : Type} {k : ℕ} {c : Fin k → With R X Y β} {a : Fin k → β} (hc : ∀ i, (c i).via f = pure (a i)) : (each k c).via f = pure a := by
    induction k with
    | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
    | succ k ih => rw [each_succ, via_bind, hc, pure_bind, via_bind, ih fun i => hc i.succ, pure_bind, via_pure]; exact congrArg pure (Fin.cons_self_tail a)
  have one (x : Hash R) : (look (A := Y) (.hash x)).via f = pure (g (.hash x)) := (via_call ..).trans ((hf _).trans (congrArg pure (a₁ x)))
  have two : (look (A := Y) (.pads l)).via f = pure (g (.pads l)) := (via_call ..).trans ((hf _).trans (congrArg pure (a₂ l)))
  rw [Mine.send, via_bind, two, pure_bind, via_bind]
  simp only [term_eq h A chals y z]
  cases l with
  | commit a => rfl
  | list l => rfl
  | step v =>
    rw [Mine.covers, via_bind, all (a := lockedAt g C' ⟨Honest.bare A chals, values key V, n, fun _ => y⟩ j (.step v)) fun i => by
      simp only [lockedAt, ← response_eq h A chals z.1, ← accept_eq h A chals z.1]
      split_ifs
      exacts [(via_map ..).trans (congrArg _ (one _)), rfl], pure_bind, via_bind,
      all (a := streamAt g C' ⟨Honest.bare A chals, values key V, n, fun _ => y⟩ v j) fun i => by
        simp only [streamAt, ← chain_eq h A chals z]
        split_ifs
        exacts [one _, rfl], pure_bind, via_pure, pure_bind, via_pure]
    simp only [sentAt, streamsAt, Pads.plain, Prod.mk_add_mk, zero_add]

end MoulinTables.Run.When
