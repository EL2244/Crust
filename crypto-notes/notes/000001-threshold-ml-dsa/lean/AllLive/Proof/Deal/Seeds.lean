import AllLive.Proof.Deal.Quiet
import AllLive.Proof.Facts.Splits
/-! # The seeds of pieces are hidden names -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Rime (Key)
variable {G : Setting} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

theorem same_map (l : PMF α) (g : α → β) : (g <$> sample l : Prog Q R β).Same (sample (l.map g)) :=
  (Prog.Same.sample_map l g pure).symm.trans (.of_eq (bind_pure _))
theorem same_each {n : ℕ} {f : Fin n → Prog Q R α} {l : Fin n → PMF α} (h : ∀ i, (f i).Same (sample (l i))) :
    (each n f).Same (sample (each n l)) := by
  induction n with
  | zero => exact (Prog.Same.sample_pure _ pure).symm.trans (.of_eq (bind_pure _))
  | succ n ih =>
    refine ((h 0).bind fun a => ((ih fun i => h i.succ).left _).trans (same_map _ fun v : Fin n → α => (Fin.cons a v : Fin (n + 1) → α))).trans ?_
    exact ((Prog.Same.of_eq (bind_pure _).symm).trans ((Prog.Same.sample_bind _ _ pure).trans (.right _ fun _ => .of_eq (bind_pure _)))).symm
theorem same_first (i : G.Party) (l : List (Fin 32)) :
    (firstG (G := G) (fun _ => sample (G.r.pieceLaw i)) l : Prog Q R _).Same (sample (G.r.dealtLaw i l.length)) := by
  induction l with
  | nil => exact (Prog.Same.sample_pure _ pure).symm.trans (.of_eq (bind_pure _))
  | cons n l ih =>
    refine .trans (.right _ fun x => ?_) ((Prog.Same.sample_bind _ _ pure).symm.trans (.of_eq (bind_pure _)))
    rw [bind_pure]
    split_ifs
    · exact (Prog.Same.sample_pure _ pure).symm.trans (.of_eq (bind_pure _))
    · exact ih

/-- The digits that ExpandS gives. -/
abbrev Digs := Vec 5 (Fin 9) × Vec 6 (Fin 9)
theorem keyOf_eq : keyOf = Digits.key := by
  funext b; exact Prod.ext (funext fun j => by simp [keyOf, Digits.key]; ring) (funext fun j => by simp [keyOf, Digits.key]; ring)
theorem pieceLaw_stock {r : Row} (h : r.kind = .stock) (i : r.Party) : r.pieceLaw i = (unif Digs).map (r.window i ∘ keyOf) := by
  rw [Row.pieceLaw, h, key_eq, PMF.map_comp, keyOf_eq]
namespace Seeds
abbrev Draws (G : Setting) := G.Party × Fin 32
section
variable (ora : (z : Ora G.r G.κ) → Prog Q R z.Ans) (D : (u : Use G.r) → Prog Q R u.Ans) (sec : Draws G → Prog Q R Digs)
def draw (i : G.Party) (n : Fin 32) : Prog Q R Pair := match G.r.kind with
  | .narrow => G.r.narrow <$> D (.bytes i n) | .stock => (G.r.window i ∘ keyOf) <$> sec (i, n)
def parcel (ek : G.Party → G.κ.EK) (head : Head) (i : G.Party) (s : Share G.r) : Prog Q R (Parcel G.r G.κ) :=
  G.κ.enc (ek i) <$> D (.coins i) >>= fun y => (if i ∈ G.Cᶜ then (y.1, ·) <$> sample (unif Key) else pure y) >>= fun c =>
    (wrap head i s c).via ora
/-- The dealer, where `sec` gives the key that a seed expands to. -/
def dealer (ek : G.Party → G.κ.EK) := dealG ora (D .rho) (each _ fun i => firstG (G := G) (draw D sec i) (List.finRange 32))
  (each _ fun i => each _ fun j => D (.key (min i j) (max i j))) (parcel ora D ek) ek
theorem dealer_via (r : (x : Q) → Prog Q' R' (R x)) (ek) :
    (dealer ora D sec ek).via r = dealer (fun z => (ora z).via r) (fun u => (D u).via r) (fun h => (sec h).via r) ek := by
  have d (i n) : (draw D sec i n).via r = draw (fun u => (D u).via r) (fun h => (sec h).via r) i n := by
    unfold draw; split <;> exact Common.via_map ..
  have p (h i s) : (parcel ora D ek h i s).via r = parcel (fun z => (ora z).via r) (fun u => (D u).via r) ek h i s := by
    simp only [parcel, Common.via_bind, Common.via_map, Common.via_ite, Common.via_via, Common.via_sample, Common.via_pure]
  simp only [dealer, dealG_via, Common.via_each, firstG_via, d, p]
end
abbrev U (G : Setting) := Ask Dig (Draws G) Unit (Ora G.r G.κ ⊕ Use G.r)
abbrev W (G : Setting) := Cells Dig (Draws G) (fun _ : Unit => Digs) (Apart G)
def asks (a : U G) : Prog (U G) (Ask.Ans (fun _ => Digs) (Apart G)) (a.Ans (fun _ => Digs) (Apart G)) := call a
def lift : (z : Ora G.r G.κ) → Prog (U G) (Ask.Ans (fun _ => Digs) (Apart G)) z.Ans
  | .inr (.expandS n) => asks (.pub n ()) | z => asks (.other (.inl z))
def run (A : Adversary G) :=
  playG lift lift (dealer lift (fun u => asks (.other (.inr u))) fun h => asks (.sec h ())) (fun _ => loadDealt) A

/-! ## The seeds are names -/
def placeL : (z : Ora G.r G.κ ⊕ Use G.r) → (c : Keyed.Cell Dig (Draws G) Unit ⊕ Ora G.r G.κ ⊕ Use G.r) × (W G c → Apart G z)
  | .inl (.inr (.expandS n)) => ⟨.inl (.base n ()), id⟩ | .inr (.seed i n) => ⟨.inl (.name (i, n)), id⟩ | z => ⟨.inr z, id⟩
def backL : Keyed.Cell Dig (Draws G) Unit ⊕ Ora G.r G.κ ⊕ Use G.r → Ora G.r G.κ ⊕ Use G.r
  | .inl (.base n _) => .inl (.inr (.expandS n)) | .inl (.name h) => .inr (.seed h.1 h.2) | .inl (.own ..) => .inr .rho | .inr z => z
theorem back_placeL (z : Ora G.r G.κ ⊕ Use G.r) : backL (placeL z).1 = z := by
  rcases z with (_ | x) | u <;> [rfl; cases x <;> rfl; cases u <;> rfl]
def apartD (u : Use G.r) : Prog _ (Apart G) u.Ans := call (R := Apart G) (.inr u)
def expanded (h : Draws G) : Prog _ (Apart G) Digs := do call (R := Apart G) (.inl (.inr (.expandS (← apartD (.seed h.1 h.2)))))
theorem faked_dealer (ek) : (deal own (fun i => do
      let y ← encapsulate own ek i
      if i ∈ G.Cᶜ then (y.1, ·) <$> sample (unif Key) else pure y) ek).via apart =
    dealer pub apartD expanded ek := by
  have d (i n) : (drawPiece own i n).via apart = draw (G := G) apartD expanded i n := by
    unfold drawPiece draw; generalize G.r.kind = k; cases k <;> rfl
  rw [deal_eq, dealG_via]
  simp only [Common.via_each, firstG_via, d, Common.via_call, dealer, parcel, encapsulate, Common.via_bind, Common.via_map, Common.via_ite, LawfulMonad.bind_assoc, wrap_via]
  simp only [dealG, parcel, wrap_via]
  rfl
theorem early_eq (A : Adversary G) : world (fun _ => unif Digs) apartLaw false (run A) = (faked G.Cᶜ).chance A := by
  have o : (fun z => (lift z).via (route false)) = fun z => (pub z).via fun z => readAt (placeL (G := G) z) := by
    funext z; rcases z with _ | x <;> [rfl; cases x <;> rfl]
  rw [faked, chance_aparted, playG_quiet (fun _ => id) (fun _ => zero_loadDealt) (ora' := pub)
    (fun z h => by rcases z with _ | x <;> [rfl; cases x <;> first | rfl | cases h]), world,
    ← lazy_rename (fun _ => unif Digs) apartLaw (fun z => (placeL z).1) (fun z => (placeL z).2) (LeftInverse.injective back_placeL)
      fun z => by rcases z with (_ | x) | u <;> [exact PMF.map_id _; cases x <;> exact PMF.map_id _; cases u <;> exact PMF.map_id _]]
  simp only [run, playG_via, faked_dealer, dealer_via, o]
  rfl

/-! ## Each draw has a cell of its own -/
abbrev Z (G : Setting) := Use G.r ⊕ Draws G
abbrev V : Z G → Type := Two Use.Ans fun _ => Digs
def cells : (z : Z G) → PMF (V z) | .inl u => u.law | .inr _ => unif Digs
def placeR : (z : Ora G.r G.κ ⊕ Z G) → (c : Keyed.Cell Dig (Draws G) Unit ⊕ Ora G.r G.κ ⊕ Use G.r) × (W G c → Two Ora.Ans V z)
  | .inl (.inr (.expandS n)) => ⟨.inl (.base n ()), id⟩ | .inl z => ⟨.inr (.inl z), id⟩
  | .inr (.inl u) => ⟨.inr (.inr u), id⟩ | .inr (.inr h) => ⟨.inl (.own h ()), id⟩
def backR : Keyed.Cell Dig (Draws G) Unit ⊕ Ora G.r G.κ ⊕ Use G.r → Ora G.r G.κ ⊕ Z G
  | .inl (.base n _) => .inl (.inr (.expandS n)) | .inl (.name _) => .inr (.inl .rho) | .inl (.own h _) => .inr (.inr h)
  | .inr (.inl z) => .inl z | .inr (.inr u) => .inr (.inl u)
theorem back_placeR (z : Ora G.r G.κ ⊕ Z G) : backR (placeR z).1 = z := by
  rcases z with (_ | x) | _ | _ <;> [rfl; cases x <;> rfl; rfl; rfl]
def cell (z : Z G) : Prog (Ora G.r G.κ ⊕ Z G) (Two Ora.Ans V) (V z) := call (Sum.inr z)
def used (i : G.Party) (n : Fin 32) : Set (Z G) := {.inl (.bytes i n), .inr (i, n)}
theorem fresh_draw (i n) : Fresh cells (used i n) (draw (fun u => cell (.inl u)) (fun h => cell (.inr h)) i n) (sample (G.r.pieceLaw i)) := by
  unfold draw
  split
  · next h => rw [Row.pieceLaw, h]; exact (((Fresh.cell _).map _).mono (by simp [used])).same (same_map _ _)
  · next h => rw [pieceLaw_stock h]; exact (((Fresh.cell _).map _).mono (by simp [used])).same (same_map _ _)
theorem fresh_first (i : G.Party) {l : List (Fin 32)} (h : l.Nodup) : Fresh cells (⋃ n ∈ l, used i n)
    (firstG (G := G) (draw (fun u => cell (.inl u)) (fun h => cell (.inr h)) i) l) (firstG (G := G) (fun _ => sample (G.r.pieceLaw i)) l) := by
  induction l with
  | nil => exact .pure' _
  | cons n l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.1 h
    refine ((fresh_draw i n).bind (fun _ => .ite (.pure' _) (ih hl)) ?_).mono (by simp)
    simp only [Set.disjoint_iUnion_right]
    intro m hm
    have : n ≠ m := fun e => hn (e ▸ hm)
    simp [used, this, this.symm]
theorem fresh_keys : Fresh cells {z | ∃ i j, z = .inl (.key i j)} (each _ fun i => each _ fun j => cell (.inl (.key (min i j) (max i j))))
    (sorted (G := G) <$> sample (unif _)) := by
  let T : Ora G.r G.κ ⊕ G.Party × G.Party → Type := Two Ora.Ans fun _ => Key
  have := Fresh.table (ν' := cells) (e := fun p : G.Party × G.Party => .inl (.key p.1 p.2)) (fun _ _ h => by simpa [Prod.ext_iff] using h)
    (redrawn_unif (U := fun _ => Key)) (each G.r.N fun i => each G.r.N fun j => call (R := T) (.inr (min i j, max i j)))
  simp only [Common.via_each, Common.via_call, toCells, fill, each_pure] at this
  exact (this.mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, _, rfl⟩)).same
    (Prog.Same.sample_unif_equiv (Equiv.curry ..) fun t => pure (sorted t))
theorem fresh_parcel (ek head) (i : G.Party) (s) :
    Fresh cells {.inl (.coins i)} (parcel pub (fun u => cell (.inl u)) ek head i s) (drawnParcel false ek head i s) := by
  refine Fresh.same (q := parcel call (fun u => sample u.law) ek head i s) (Fresh.before ((Fresh.cell (ν' := cells) (.inl (.coins i))).map _) fun y =>
    .after (.ite (.map _ (.sample' _)) (.pure' _)) fun c => ?_) (.of_eq ?_)
  · rw [Common.via_self]; exact .left _
  by_cases h : i ∈ G.C <;> simp only [parcel, Common.via_self, drawnParcel, Finset.mem_compl, h, not_true, not_false_eq_true, if_true, if_false] <;> rfl
theorem late_eq (A : Adversary G) : world (fun _ => unif Digs) apartLaw true (run A) = (drawn G false).chance A := by
  have o : (fun z => (lift z).via (route true)) = fun z => (pub z).via fun z => readAt (placeR (G := G) z) := by
    funext z; rcases z with _ | x <;> [rfl; cases x <;> rfl]
  have e : (run A).via (route true) = (playG pub pub (dealer pub (fun u => cell (.inl u)) fun h => cell (.inr h)) (fun _ => loadDealt) A).via
      fun z => (placeR z).2 <$> call (placeR z).1 := by
    simp only [run, playG_via, dealer_via, o]; rfl
  rw [world, e, lazy_rename (νZ := laws Ora.law cells) _ _ _ _ (LeftInverse.injective back_placeR) (fun z => by
    rcases z with (_ | x) | _ | _ <;> [exact PMF.map_id _; cases x <;> exact PMF.map_id _; exact PMF.map_id _; exact PMF.map_id _]),
    chance_drawn, fresh_playG (dealer' := dealDrawn false) fun ek => ?_]
  rw [dealDrawn_eq]
  refine fresh_dealG (Fresh.cell _) ((Fresh.each (fun i => fresh_first i (List.nodup_finRange 32)) fun i j ne => ?_).same
    (same_each fun i => same_first i _)) fresh_keys (fresh_parcel ek) (fun i j ne => by simpa using ne) ?_ ?_ ?_
  · simp [Set.disjoint_left, used]; aesop
  · simp [Set.disjoint_left, used]
  · simp [Set.disjoint_left, used]; rintro _ _ _ rfl; simp
  · simp [Set.disjoint_left]; rintro _ _ _ rfl; simp
end Seeds

theorem hidesSeeds : HidesSeeds := fun G A _ _ v M hv hs => by
  let c : Ora G.r G.κ → Bool := fun | .inr (.expandS _) => true | _ => false
  have le (z) (h : c z) : ofDealer z := by rcases z with _ | x <;> [cases h; cases x <;> first | rfl | cases h]
  have one (z) : Law.Calls Ask.isPub (Seeds.lift z) (c z).toNat := by
    rcases z with _ | x <;> [skip; cases x] <;> exact ⟨le_rfl, fun _ => trivial⟩
  have oth (u : Use G.r) : Law.Calls Ask.isPub (Seeds.asks (.other (.inr u))) 0 := ⟨le_rfl, fun _ => trivial⟩
  have first (i : G.Party) (l : List (Fin 32)) : Law.Calls Ask.isPub (firstG (G := G) (Seeds.draw (fun u => Seeds.asks (.other (.inr u)))
      (fun h => Seeds.asks (.sec h ())) i) l) 0 := by
    induction l with
    | nil => trivial
    | cons n l ih =>
      refine calls_add (n := 0) (m := 0) ?_ fun _ => calls_ite trivial ih
      unfold Seeds.draw; split <;> exact ⟨le_rfl, fun _ => trivial⟩
  have := hide_playG le (loader := fun _ => loadDealt) (fun _ d i p => .of_le le (zero_loadDealt d i p))
    (fun _ => unif Digs) apartLaw (ora := Seeds.lift) (adv := Seeds.lift)
    (dealer := Seeds.dealer Seeds.lift (fun u => Seeds.asks (.other (.inr u))) fun h => Seeds.asks (.sec h ()))
    one (fun z => by rcases z with _ | x <;> [skip; cases x] <;> exact ⟨rfl, one_pos, fun _ => trivial⟩)
    (fun ek => Law.calls_mono (calls_dealG (n := 0) (fun _ => one _) (fun _ => one _) (oth _) (calls_each (first · _))
      (calls_each (n := 0) fun i => calls_each (n := 0) fun j => oth (.key (min i j) (max i j))) fun h i s => calls_add (n := 0) (m := 0) (calls_map _ (oth _)) fun _ =>
        calls_add (n := 0) (m := 0) (calls_ite (calls_map _ (calls_sample _)) trivial) fun _ =>
          ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) (Nat.zero_le _)) hv hs
  have e := Seeds.early_eq A; have l := Seeds.late_eq A
  unfold Seeds.run at e l
  simpa only [e, l, card_dig, Hidden, Fintype.card_prod, Fintype.card_fin, mul_comm G.r.N 32] using this
end AllLive.Proof
