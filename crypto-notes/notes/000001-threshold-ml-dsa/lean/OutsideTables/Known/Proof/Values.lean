import OutsideTables.Known.Statement
import OutsideTables.Proof.Wire.Grid
import Common.Tools.Prog

/-! # Each message with all streams is the message of the game plus a known term -/
noncomputable section
namespace OutsideTables.Wire.Known
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {κ : (z : Table R) → z.Val} {Q : Type} {A : Q → Type}

theorem look_rows (z) : Prog.via (α := Streams R) (reading C Cs κ) (look (.rows z) : With R Q A _) =
    (fun v k a j => if a ∈ C ∨ j ∈ Cs then κ (.rows z) k a j else v k a j) <$> look (.rows z) := via_call ..
theorem look_parts (n) : Prog.via (α := p.Helper → p.Holder → Parts R) (reading C Cs κ) (look (.parts n) : With R Q A _) =
    (fun v a j => if a ∈ C ∨ j ∈ Cs then κ (.parts n) a j else v a j) <$> look (.parts n) := via_call ..
theorem look_seeds (n) : Prog.via (α := p.Helper → p.Holder → Word) (reading C Cs κ) (look (.seeds n) : With R Q A _) =
    (fun v a j => if a ∈ C ∨ j ∈ Cs then κ (.seeds n) a j else v a j) <$> look (.seeds n) := via_call ..
theorem look_makers (n) : Prog.via (α := Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq) (reading C Cs κ) (look (.makers n) : With R Q A _) =
    (fun v e => if ∃ a ∈ C, a ∈ e then κ (.makers n) e else v e) <$> look (.makers n) := via_call ..
theorem look_pads (l : Label R) : Prog.via (α := Sym2 p.Holder → l.Msg) (reading C Cs κ) (look (.pads l) : With R Q A _) =
    (fun v e => if ∃ j ∈ Cs, j ∈ e then κ (.pads l) e else v e) <$> look (.pads l) := via_call ..
theorem look_mac (b a j s) : Prog.via (α := Word) (reading C Cs κ) (look (.mac b a j s) : With R Q A _) =
    if a ∈ C ∨ j ∈ Cs then pure (κ (.mac b a j s)) else look (.mac b a j s) := via_call ..
theorem look_cover (n a x y) : Prog.via (α := Vec 5 Fq) (reading C Cs κ) (look (.oracle (.cover n a x y)) : With R Q A _) = look (.oracle (.cover n a x y)) := via_call ..
theorem look_wrap (n a x) : Prog.via (α := Wrap R) (reading C Cs κ) (look (.oracle (.wrap n a x)) : With R Q A _) = look (.oracle (.wrap n a x)) := via_call ..
theorem look_show (n a x y) : Prog.via (α := Word) (reading C Cs κ) (look (.oracle (.show n a x y)) : With R Q A _) = look (.oracle (.show n a x y)) := via_call ..
theorem look_commit (n a x) : Prog.via (α := Long) (reading C Cs κ) (look (.oracle (.commit n a x)) : With R Q A _) = look (.oracle (.commit n a x)) := via_call ..
theorem sum_patch {ι V : Type} [AddCommGroup V] (S D : Finset ι) (k v : ι → V) {P : ι → Prop} {_ : DecidablePred P} [DecidableEq ι]
    (h : ∀ i ∈ S, P i ↔ i ∈ D) : ∑ i ∈ S, (if P i then k i else v i) = ∑ i ∈ S \ D, v i + ∑ i ∈ S ∩ D, k i := by
  rw [sum_ite, add_comm]
  congr 2 <;> ext i <;> simp only [mem_filter, mem_sdiff, mem_inter] <;> exact and_congr_right fun hi => by rw [h i hi]
variable {a : p.Helper} (ha : a ∉ C)
include ha
theorem rows_patch (m : Mine R) (kits : ℕ) (z : Home p) (S : Finset p.Holder) (v : Streams R) :
    m.rows kits z a S (fun k a j => if a ∈ C ∨ j ∈ Cs then κ (.rows z) k a j else v k a j) = m.rows kits z a (S \ Cs) v + inRows Cs κ z a S := by
  funext k
  simp only [Mine.rows, inRows, Pi.add_apply]
  split_ifs
  · rw [sum_patch S Cs _ _ fun i _ => by simp [ha]]; abel
  · simp
theorem via_rows (m : Mine R) (kits : ℕ) (z : Home p) (S : Finset p.Holder) : (m.rows kits z a (S \ ∅) <$> look (.rows z) : With R Q A _).via (reading C Cs κ) =
    (· + inRows Cs κ z a S) <$> m.rows kits z a (S \ Cs) <$> look (.rows z) := by
  simp only [via_map, look_rows, look_parts, look_seeds, look_makers, look_pads, look_mac, look_cover, look_wrap, look_show, look_commit, Functor.map_map, sdiff_empty, rows_patch ha]
theorem via_enrol (m : Mine R) (S : Finset p.Holder) : (enrol ∅ m a S : With R Q A _).via (reading C Cs κ) =
    (· + inRows Cs κ (.enrol S) a S) <$> enrol Cs m a S := via_rows ha ..
omit ha in
theorem pads_patch {n : ℕ} {C : Finset (Fin n)} {a : Fin n} (ha : a ∉ C) {V : Type} [AddCommGroup V] (O : Finset (Fin n)) (k v : Sym2 (Fin n) → V) :
    ∑ l ∈ (O \ ∅).erase a, signed a l (if ∃ c ∈ C, c ∈ s(a, l) then k s(a, l) else v s(a, l)) =
      ∑ l ∈ (O \ C).erase a, signed a l (v s(a, l)) + ∑ l ∈ O ∩ C, signed a l (k s(a, l)) := by
  simp only [apply_ite (signed a _)]
  rw [sum_patch _ C _ _ fun l _ => by
    simp only [Sym2.mem_iff]; exact ⟨fun ⟨c, hc, e⟩ => e.elim (fun e => (ha (e ▸ hc)).elim) (· ▸ hc), fun h => ⟨l, h, .inr rfl⟩⟩]
  congr 2 <;> ext l <;> simp only [mem_sdiff, mem_erase, mem_inter, sdiff_empty]
  · tauto
  · exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => ha (e ▸ h.2), h.1⟩, h.2⟩⟩
theorem via_gift (m : Mine R) (ν : Named R) (M : Mat) (S : Finset p.Holder) (n : Name) (y : Pair) :
    (gift ∅ ∅ m { ν with token := 0, seed := 0 } M a S n y : With R Q A _).via (reading C Cs κ) =
      (fun g => (g.1 + inGift C Cs κ n a S, g.2)) <$> gift C Cs m (naming Cs κ S ν) M a S n y := by
  have t (π : p.Helper → p.Holder → Parts R) : ∑ j ∈ S, (if a ∈ C ∨ j ∈ Cs then κ (.parts n) a j else π a j) =
      ∑ j ∈ S \ Cs, π a j + inParts Cs κ n a S := sum_patch S Cs _ _ fun i _ => by simp [ha]
  simp only [gift, via_bind, look_rows, look_parts, look_seeds, look_makers, look_pads, look_mac, look_cover, look_wrap, look_show, look_commit, bind_map_left, map_bind, pads_patch ha, via_ite]
  refine congrArg _ (funext fun r => congrArg _ (funext fun pad => congrArg _ (funext fun π => ?_)))
  rw [show ∑ j ∈ S \ ∅, (if a ∈ C ∨ j ∈ Cs then κ (.parts n) a j else π a j) = _ from (sum_congr sdiff_empty fun _ _ => rfl).trans (t π),
    show (0 : Name → p.Helper → R.Tok × (Bool → R.K)) n a = 0 from rfl, add_zero,
    show (∑ j ∈ S \ Cs, π a j + inParts Cs κ n a S).2.2 = (∑ j ∈ S \ Cs, π a j).2.2 + (naming Cs κ S ν).token n a from rfl]
  generalize (∑ j ∈ S \ Cs, π a j).2.2 + (naming Cs κ S ν).token n a = τ
  simp only [sdiff_empty, rows_patch ha]
  split_ifs with h
  all_goals simp only [via_bind, look_rows, look_parts, look_seeds, look_makers, look_pads, look_mac, look_cover, look_wrap, look_show, look_commit, via_pure, map_bind, map_pure, naming, Pi.zero_apply, add_zero, Prod.snd_add, Prod.fst_add, inGift, if_pos, if_neg, not_false_eq_true, *]
  all_goals first
    | (refine congrArg _ (Prod.ext (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))) rfl) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> abel)
    | (refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _
        (Prod.ext (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))) rfl))))) <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel)
theorem via_sealing (ν : Named R) (S : Finset p.Holder) (n : Name) :
    (sealing ∅ { ν with token := 0, seed := 0 } a S n : With R Q A _).via (reading C Cs κ) = sealing Cs (naming Cs κ S ν) a S n := by
  have t (e : p.Helper → p.Holder → Word) : ∑ j ∈ S, (if a ∈ C ∨ j ∈ Cs then κ (.seeds n) a j else e a j) =
      ∑ j ∈ S \ Cs, e a j + ∑ j ∈ S ∩ Cs, κ (.seeds n) a j := sum_patch S Cs _ _ fun i _ => by simp [ha]
  simp only [sealing, via_ite, via_bind, look_rows, look_parts, look_seeds, look_makers, look_pads, look_mac, look_cover, look_wrap, look_show, look_commit, bind_map_left, via_pure, naming, Pi.zero_apply]
  split_ifs
  · refine congrArg _ (funext fun e => ?_)
    rw [add_zero, show ∑ j ∈ S \ ∅, (if a ∈ C ∨ j ∈ Cs then κ (.seeds n) a j else e a j) = _ from (sum_congr sdiff_empty fun _ _ => rfl).trans (t e)]
  · rfl
theorem via_hand (m : Mine R) (ν : Named R) (M : Mat) (noise : Name → PMF Pair) (b : Name) (x : Order p) :
    (hand ∅ ∅ m { ν with token := 0, seed := 0 } M a noise b x : With R Q A _).via (reading C Cs κ) =
      handed C Cs κ a b x <$> hand C Cs m (naming Cs κ x.signers ν) M a noise b x := by
  have g : (each p.most fun i => if i < x.attempts then do
        gift ∅ ∅ m { ν with token := 0, seed := 0 } M a x.signers (nameOf b i) (← sample (noise (nameOf b i))) else pure 0 : With R Q A _).via (reading C Cs κ) =
      (fun v (i : Fin p.most) => (if i.val < x.attempts then (v i).1 + inGift C Cs κ (nameOf b i) a x.signers else (v i).1, (v i).2)) <$> each p.most fun i =>
        if i < x.attempts then do gift C Cs m (naming Cs κ x.signers ν) M a x.signers (nameOf b i) (← sample (noise (nameOf b i))) else pure 0 := by
    rw [via_each, ← each_map _ fun (i : Fin p.most) (y : Gift R × (Bool → Word)) =>
      (if i.val < x.attempts then y.1 + inGift C Cs κ (nameOf b i) a x.signers else y.1, y.2)]
    refine congrArg _ (funext fun i => ?_)
    split_ifs
    · simp only [via_bind, via_sample, via_gift ha, map_bind]
    · rfl
  have k : (each p.most fun t => if R.κ * t < x.kits then m.rows x.kits (.kits b t) a (x.signers \ ∅) <$> look (.rows (.kits b t)) else pure 0 :
      With R Q A _).via (reading C Cs κ) = (fun v (t : Fin p.most) => if R.κ * t.val < x.kits then v t + inRows Cs κ (.kits b t) a x.signers else v t) <$> each p.most fun t =>
        if R.κ * t < x.kits then m.rows x.kits (.kits b t) a (x.signers \ Cs) <$> look (.rows (.kits b t)) else pure 0 := by
    rw [via_each, ← each_map _ fun (t : Fin p.most) (y : Rows R) => if R.κ * t.val < x.kits then y + inRows Cs κ (.kits b t) a x.signers else y]
    refine congrArg _ (funext fun i => ?_)
    split_ifs
    · exact via_rows ha ..
    · rfl
  have c : (each p.most fun i => if i < x.coins then sealing ∅ { ν with token := 0, seed := 0 } a x.signers (nameOf b i) else pure 0 :
      With R Q A _).via (reading C Cs κ) = each p.most fun i => if i < x.coins then sealing Cs (naming Cs κ x.signers ν) a x.signers (nameOf b i) else pure 0 := by
    simp only [via_each, via_ite, via_sealing ha, via_pure]
  have d (s : Sealed p) : (each p.N fun j => if j ∈ x.signers \ ∅ then look (.mac b a j s) else pure 0 : With R Q A _).via (reading C Cs κ) =
      (fun v j => if j ∈ x.signers ∩ Cs then κ (.mac b a j s) else v j) <$> each p.N fun j => if j ∈ x.signers \ Cs then look (.mac b a j s) else pure 0 := by
    rw [via_each, ← each_map _ fun (j : Fin p.N) (y : Word) => if j ∈ x.signers ∩ Cs then κ (.mac b a j s) else y]
    refine congrArg _ (funext fun j => ?_)
    by_cases h : j ∈ x.signers <;> by_cases h' : j ∈ Cs <;> simp [look_rows, look_parts, look_seeds, look_makers, look_pads, look_mac, look_cover, look_wrap, look_show, look_commit, *]
  simp only [hand, via_bind, g, k, c, d, bind_map_left, map_bind, via_pure, map_pure]
  rfl
omit ha
variable {j : p.Holder} (hj : j ∉ Cs)
include hj
theorem via_send (l : Label R) : (send ∅ ∅ j l : With R Q A _).via (reading C Cs κ) = (· + inMessage C Cs κ j l) <$> send C Cs j l := by
  have e : (each 3 fun g => look (.rows (homes (R := R) l.listing.signers l.position g)) : With R Q A _).via (reading C Cs κ) =
      (fun v g k a j => if a ∈ C ∨ j ∈ Cs then κ (.rows (homes (R := R) l.listing.signers l.position g)) k a j else v g k a j) <$>
        each 3 fun g => look (.rows (homes (R := R) l.listing.signers l.position g)) := by
    rw [via_each, ← each_map _ fun g (v : Streams R) k a j => if a ∈ C ∨ j ∈ Cs then κ (.rows (homes (R := R) l.listing.signers l.position g)) k a j else v k a j]
    rfl
  simp only [send, via_bind, e, look_rows, look_parts, look_seeds, look_makers, look_pads, look_mac, look_cover, look_wrap, look_show, look_commit, bind_map_left, map_bind, via_pure, map_pure]
  refine congrArg _ (funext fun r => congrArg _ (funext fun π => congrArg _ (funext fun s => congrArg _ (funext fun pad => congrArg _ ?_))))
  have known {β : Type} [AddCommGroup β] (y : Item) (g k : p.Helper → β) : (fun t => if p.keeper y t ∈ (∅ : Finset p.Helper) then 0 else
      if p.keeper y t ∈ C ∨ j ∈ Cs then k (p.keeper y t) else g (p.keeper y t)) =
      (fun t => if p.keeper y t ∈ C then 0 else g (p.keeper y t)) + fun t => if p.keeper y t ∈ C then k (p.keeper y t) else 0 := by
    funext t; by_cases h : p.keeper y t ∈ C <;> simp [h, hj]
  have held : (fun k => (k.grid R).weigh (R.senders (homes (R := R) l.listing.signers l.position k.group) k) ∅ fun a =>
      if a ∈ C ∨ j ∈ Cs then κ (.rows (homes (R := R) l.listing.signers l.position k.group)) k a j else r k.group k a j : Held R) =
      (fun k => (k.grid R).weigh (R.senders (homes (R := R) l.listing.signers l.position k.group) k) C (r k.group k · j)) +
      fun k => (k.grid R).weigh (R.senders (homes (R := R) l.listing.signers l.position k.group) k) Cᶜ
        (κ (.rows (homes (R := R) l.listing.signers l.position k.group)) k · j) := by
    funext k t
    rw [Pi.add_apply, Pi.add_apply, Grid.weigh_off _ C, Grid.weigh_off _ Cᶜ, ← Grid.weigh_add]
    exact Grid.weigh_congr (fun a _ _ => by by_cases h : a ∈ C <;> simp [h, hj]) t
  rw [held, known _ (π · j) (κ (.parts l.position.attempt) · j), known _ (s · j) (κ (.seeds l.listing.coin) · j), term_add, pads_patch hj, inMessage]
  abel
theorem via_macs (W : Desk R) (b : Name) (c : Sealed p) (mac : Word) : (macsHold ∅ W j b c mac : With R Q A _).via (reading C Cs κ) =
    macsHold C W j b c (mac - (W.book.orders b).elim 0 fun x => ∑ a ∈ C, κ (.mac b a j (own c b x a))) := by
  unfold macsHold
  rcases W.book.orders b with _ | x
  · rfl
  have e : (each p.M fun a => if a ∈ (∅ : Finset p.Helper) then pure 0 else look (.mac b a j (own c b x a)) : With R Q A _).via (reading C Cs κ) =
      (fun v a => v a + if a ∈ C then κ (.mac b a j (own c b x a)) else 0) <$> each p.M fun a => if a ∈ C then pure 0 else look (.mac b a j (own c b x a)) := by
    rw [via_each, ← each_map _ fun a (y : Word) => y + if a ∈ C then κ (.mac b a j (own c b x a)) else 0]
    refine congrArg _ (funext fun a => ?_)
    by_cases h : a ∈ C <;> simp [look_rows, look_parts, look_seeds, look_makers, look_pads, look_mac, look_cover, look_wrap, look_show, look_commit, *]
  simp only [Option.elim_some, via_map, e, Functor.map_map, sum_add_distrib, sum_ite_mem, univ_inter, sub_eq_iff_eq_add]

end OutsideTables.Wire.Known
