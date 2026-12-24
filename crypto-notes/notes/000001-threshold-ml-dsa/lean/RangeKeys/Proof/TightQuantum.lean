import RangeKeys.Statement.Tight
import RangeKeys.Proof.ListsQuantum
import RangeKeys.Proof.FullQuantum
import ShortLived.Proof.ManyQuantum
/-! # The solvers after `toMany` are quantum programs around a quantum adversary -/
noncomputable section
namespace RangeKeys.Tight
open Common Common.Hop Quantum ShortLived ShortLived.Layers Classical Finset Function RangeKeys.Solver
variable {G : Setting} (E : Fin G.f ↪ Party G) {w : ℕ} {α α' : Type}

/-- The steps of `toMany`, with no last step. -/
def steps := framed (R' := Many.Move.Reply) (C := (Rho × Mat) × Pairs G) Own.law
  (fun a : Rho × Mat => (fun k => ((a, fun i => (k i).1), (a, k), (([], fun _ => none) : List (Fin G.U) × Shown G))) <$>
    each G.N fun _ => G.Γ.keygen.via hashed) Prod.fst (fun c => meetAll hashed (meets E) c.1.2 c.2) fun _ _ => pure ()
def namingQ (a : Rho × Mat) (f : RangeKeys.Forgery G) (s : RangeKeys.State G) (o : List (Fin G.U)) : Above G (ℕ × Bytes × List Sig) := do
  let mu ← digest hashed f.pk f.msg; pure (o.findIdx (Short a f mu s ·), f.msg, f.sigs)
def frame : Layer ((Rho × Mat) × Keys G) (RangeKeys.Move.Reply (G := G)) (RangeKeys.Forgery G) (Rho × Mat)
    (Many.Move.Reply (X := Pad G.b) (Off := Mat × Pad G.b)) (ℕ × Bytes × List Sig) :=
  ⟨(steps E).σ, Own G, Own.Ans, Own.law, (steps E).first, (steps E).host, fun f u => namingQ u.1.1 f u.2.1 u.2.2.1⟩
def manyInward := inward (frame E) IsFlat
theorem toMany_inward (𝒜 : RangeKeys.Adversary G) : toMany E 𝒜 = (manyInward E).run 𝒜 := funext fun a => by
  refine Eq.trans ?_ (congrFun (inward_run _ _ 𝒜) a).symm
  refine congrArg (aside Own.law) (Eq.symm ((Law.map_bind ..).trans ((Law.map_bind ..).trans (congrArg (Prog.bind _) (funext fun k => ?_)))))
  refine (congrArg (Prog.bind · _) (Layers.serve_const (fun c : (Rho × Mat) × Pairs G => Law.nest (RangeKeys.host c.1)
    (meetAll hashed (meets E) c.1.2 c.2)) (a, k) (𝒜 (a, fun i => (k i).1)) (.empty, [], fun _ => none))).trans ((Law.map_bind ..).trans ?_)
  have e : (fun x (K : List (Fin G.U) × Shown G) => match x with
      | .inl y => meets E a.2 y K
      | .inr y => (·, K) <$> (G.Γ.sign (k y.1).2 y.2).via hashed : (x : Need G ⊕ Party G × Bytes) → _ → Above G (Below G x × _)) =
      meetAll hashed (meets E) a.2 k := by funext x K; rcases x with y | y <;> rfl
  refine Eq.trans ?_ (congrArg (fun h => Prog.serve h _ _ >>= _) e).symm
  rw [serve_serve_pair]
  refine Eq.trans ?_ (Law.map_bind _ _ _).symm
  rfl
/-- The routine of `toMany`. -/
def manyAns (u : Shown G) : (x : RangeKeys.Move G) →
    Prog (ToMany G ⊕ {z : Own G // IsFlat z}) (Two Many.Move.Reply (On IsFlat Own.Ans)) x.Reply :=
  onCalls (fun x => call (Sum.inl (Many.Move.hash x : ToMany G))) (readG (fun z h => call (Sum.inr (Subtype.mk z h))) u)
theorem many_reads : (manyInward E).Reads RangeKeys.Move.isHash Many.Move.isHash (fun s => s.1.2.2.2) manyAns fun k => max k 2 := by
  refine inward_reads (L := frame E) (p := IsFlat) (data := fun s => s.2.2.2) (fun s x hx => ?_) fun u x k hx => ?_
  · refine (framed_calls (h := fun _ => hashed) (g := fun u => readG (fun z _ => call (Sum.inr z)) u.2) Own.law (I' := Empty) Empty.elim Prod.fst
      (fun c : (Rho × Mat) × Pairs G => meetAll hashed (meets E) c.1.2 c.2) (fun _ _ => pure ())
      (fun _ _ _ => rfl) (fun _ e op u => ?_) s x hx).trans (congrArg _ ?_)
    · show (fun r => (r.1, u.1, r.2)) <$> (answerG e op u.2).via (atSigner 0) = _
      rw [answerG_readG, Common.via_map, via_readG, Functor.map_map]; rfl
    · refine Eq.trans ?_ (via_onCalls ..).symm
      congr 1
      funext e op; refine Eq.trans ?_ (via_readG _ _ _ e op).symm; rfl
  · have two : 2 ≤ max k 2 := le_max_right ..
    cases x with
    | hash y => exact weigh_below rfl (le_max_left ..)
    | commit e op =>
      simp only [manyAns, onCalls, readG]
      split
      · exact weigh_map _ (weigh_side _ (by omega))
      · exact ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    | _ => cases hx
variable {E}
/-- A mark on the calls below, as a mark on the calls to signer `j`. -/
def pulled (c : ToMany G ⊕ Own G → Bool) (j : ℕ) : ToSigner G ⊕ Own G → Bool
  | .inl (.hash x) => c (.inl (.hash x)) | .inl m => c (.inl (.signer j m)) | .inr z => c (.inr z)
theorem at_calls (c : ToMany G ⊕ Own G → Bool) (j : ℕ) {p : RangeKeys.Lower G α} {n : ℕ} (h : p.Calls (pulled c j) n) :
    (p.via (atSigner j)).Calls c n := by
  refine (Prog.Calls.via (k := 1) (fun y => ?_) h).mono (by omega)
  rcases y with m | z
  · cases m <;> exact (Prog.Calls.call _).mono (one_mul _).ge
  · exact (Prog.Calls.call _).mono (one_mul _).ge
theorem meets_reached {A : Mat} {y : Need G} {κ} (h : reaches y = some κ) (K : List (Fin G.U) × Shown G) : meets E A y K =
    ((if κ ∈ K.1 then pure K.1 else (fun _ => K.1 ++ [κ]) <$> call (Sum.inl (Many.Move.new : ToMany G)) : Above G _) >>= fun o =>
      (fun r => (r.1, o, r.2)) <$> (simulated E A (some κ) y K.2).via (atSigner (o.idxOf κ))) := by
  simp only [meets, h]
  split <;> rfl
theorem many_steps (hG : G.Fit E w) {c : ToMany G → Bool} {b : Bool} {h m o n : ℕ} (hh : ∀ x, (c (.hash x)).toNat ≤ h)
    (hm : ∀ x : ToMany G, x.isHash = false → (c x).toNat ≤ m) (ho : b.toNat ≤ o)
    (l : (4 * G.N * G.Λ + 2) * o + 2 * h + (m + m) + G.N * (h * w) ≤ n) :
    (manyInward E).Steps RangeKeys.Move.isHash (Sum.elim c fun _ => b) (fun _ => True) n := by
  let d : ToMany G ⊕ Own G → Bool := Sum.elim c fun z => b && decide (IsFlat z)
  have one (x) : (hashed x : Above G Out).Calls d (h * (true : Bool).toNat) := (Prog.Calls.call _).mono (by simpa [d] using hh x)
  have onH {β : Type} {p : P β} {k : ℕ} (hp : p.Calls (fun _ => true) k) : (p.via hashed).Calls d (h * k) := Prog.Calls.via one hp
  have M (j) : Marks (pulled d j) h m o := ⟨hh, fun x hx => (by cases x <;> first | exact hm _ rfl | cases hx),
    fun z => le_trans (show (b && decide (IsFlat z)).toNat ≤ b.toNat by cases b <;> simp [Bool.toNat_le]) ho,
    fun e => show (b && decide (IsFlat (Own.vec e))) = false by rw [decide_eq_false (show ¬ IsFlat (Own.vec e) from id), Bool.and_false]⟩
  have hw : h * w ≤ G.N * (h * w) := Nat.le_mul_of_pos_left _ hG.size.1
  have touch (A) (κ) (y : Need G) (K : List (Fin G.U) × Shown G) : ((if κ ∈ K.1 then pure K.1
      else (fun _ => K.1 ++ [κ]) <$> call (Sum.inl (Many.Move.new : ToMany G)) : Above G _) >>= fun o' =>
      (fun r => (r.1, o', r.2)) <$> (simulated E A (some κ) y K.2).via (atSigner (o'.idxOf κ))).Calls d (m + price h m o y) :=
    .bind (.ite (.pure _ _) (.map ((Prog.Calls.call _).mono (hm .new rfl)))) fun _ =>
      .map (at_calls d _ (Within.simulated E (M _) _ _ y K.2))
  have base := framed_costs (ν := Own.law) (C := (Rho × Mat) × Pairs G)
    (fun a : Rho × Mat => (fun k => ((a, fun i => (k i).1), (a, k), (([], fun _ => none) : List (Fin G.U) × Shown G))) <$>
      each G.N fun _ => G.Γ.keygen.via hashed) Prod.fst (fun c => meetAll hashed (meets E) c.1.2 c.2) (fun _ _ => pure ())
    hG.size.1 (c := d) (h := h) (m := m + m) (o := o) (w := h * w) (n := n)
    (fun _ => .map ((Prog.Calls.each fun _ => onH hG.calls.1).mono (by omega))) (fun k y K => by
      cases y with
      | openings κ π v l =>
        show (meets E k.1.2 (.openings κ π v l) K).Calls d _
        rw [meets_reached rfl]; exact (touch k.1.2 κ (.openings κ π v l) K).mono (by simp only [price]; omega)
      | response κ π v l x =>
        show (meets E k.1.2 (.response κ π v l x) K).Calls d _
        rw [meets_reached rfl]; exact (touch k.1.2 κ (.response κ π v l x) K).mono (by simp only [price]; omega)
      | _ => exact .map (at_calls d 0 (Within.simulated E (M 0) _ _ _ K.2)))
    (fun _ _ _ => .map (onH (hG.calls.2.1 _ _))) (fun _ _ => trivial) (by omega)
  exact inward_steps (L := frame E) ⟨base.1, base.2.1, fun f u =>
    .bind_le (b := 0) (Prog.Calls.digest (k := h) (fun x => (one x).mono (by simp)) _ _) (fun _ => trivial) (by omega)⟩
theorem many_coded : Coded RangeKeys.Move.isHash Many.Move.isHash (manyAns (G := G)) 2 := fun A _ code => by
  refine ⟨sideOf code, fun u z v => ?_, fun t x hx => ?_⟩
  · obtain ⟨z, hz⟩ := z
    cases z with
    | pad e d => exact fun _ _ x => (Prod.mk.inj (u (.commit e 0) rfl x)).2
    | _ => exact v
  · cases x with
    | hash y => exact .inl ⟨.hash y, id, rfl, rfl, fun _ => rfl⟩
    | commit e op =>
      refine .inr ?_
      simp only [manyAns, onCalls, readG]
      split
      · exact ends_one rfl _
      · exact ends_two (R := Two Many.Move.Reply (On IsFlat Own.Ans)) (o := onSide fun _ => true)
          (x := Sum.inr ⟨.cm e op, trivial⟩) rfl (y := fun d => Sum.inr ⟨.pad e d, trivial⟩) fun _ => rfl
    | _ => cases hx
open Many.Layers in
theorem many_lattice (hG : G.Fit E w) (u : ℕ) {mk : (Rho × Mat) × Vec 6 Fq → ℕ → Prg (Many.Slot G.signer × Vec 5 ℤ)}
    {fin : (Rho × Mat) × Vec 6 Fq → ℕ × Bytes × List Sig → Many.Desk G.signer → Prg α'}
    {F : Many.Adversary G.signer → (Rho × Mat) × Vec 6 Fq → Prg α'} {k : ℕ} (h4 : 4 ≤ k)
    (hF : ∀ 𝒜, F 𝒜 = (manyLayer G.signer u Prod.fst mk fin).run 𝒜) (hf : ∀ i, Many.Layers.Fresh G.signer (mk i))
    (hmk : ∀ i j, (mk i j).Calls (fun _ => true) k) (hl : ∀ i out d, (fin i out d).Calls (fun _ => true) k) :
    Prepared (fun _ : Bytes => true) (fun 𝒜 => F (toMany E 𝒜)) (fun t : Tables G => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ))
      Solver.reading 2 (perMove G w + 3 * k) 3 := by
  let L := manyInward E
  let L' := manyLayer G.signer u Prod.fst mk fin
  have r' := Many.Layers.reads G.signer u Prod.fst mk fin (c := id) fun _ => le_rfl
  have s' : L'.Steps Many.Move.isHash (Sum.elim (fun _ => true) fun _ => true) (fun s => Many.Layers.Small G.signer u s.2) k :=
    ⟨fun i => spends_of (P := fun y : _ × _ × Many.Desk G.signer => Many.Layers.Small G.signer u y.2.2)
        (Layers.calls_up (Prog.Calls.pure _ _).law) (leaves_up ⟨fun _ _ => rfl, fun _ _ => rfl, by simp [Many.Desk.empty, opened]⟩),
      fun x s _ hs => spends_of (P := fun y : _ × _ × Many.Desk G.signer => Many.Layers.Small G.signer u y.2.2)
        (Layers.calls_up (calls_simHost _ (hmk s.1) h4 x s.2).map.law) (leaves_up (leaves_fmap (small_simHost _ (hf s.1) x hs))),
      fun out s _ => Layers.calls_up (hl _ out s.2).law⟩
  have all := many_steps hG (c := Many.Move.isHash) (b := true) (h := 1) (m := 0) (o := 1) (n := perMove G w)
    (fun _ => le_rfl) (fun x hx => by simp [hx]) le_rfl (by simp only [perMove, one_mul, mul_one]; omega)
  have msg := many_steps hG (c := (!Many.Move.isHash ·)) (b := false) (h := 0) (m := 1) (o := 0) (n := 2)
    (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) le_rfl (by simp)
  have r := (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ (many_reads E)).2.1 _ _ _ _ _ L' _ _ _ _ r'
  have s := Made.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' _ _ _ _ _ _ _ _ _ (Made.solves _ _ _ _ _ _ _ _ _ L' _ _ _ _ _ r').1 all msg s'
  have e : (fun (t : Solver.Tables G) x => (manyAns t.1 x).via (readsBoth (Many.Layers.reading G.signer) t.2)) = Solver.reading := by
    funext t x
    rw [manyAns, via_onCalls, Solver.reading]
    congr 1
    · funext y
      show right (Quantum.up (look t.2 y)) >>= _ = _
      unfold look; cases t.2 y <;> rfl
    · funext e op; rw [via_readG]; rfl
  refine prepared_of (L.comp L') (data := fun s => (s.1.1.2.2.2, s.2.2.table)) (fun 𝒜 => ?_) ?_
  · rw [hF, toMany_inward, composes]
  rw [← e, show perMove G w + 3 * k = perMove G w * max 1 (id 1) + (2 + 1) * k by simp]
  refine ⟨_, _, rfl, one_le_two, r, s, fun s hs => hs.2.2.2.trans (Nat.cast_le.2 (opened_le s.2.2)),
    ⟨?_, ?_⟩, small_const _, .inr (.inl ⟨fun A _ code => ?_, le_rfl, le_rfl⟩)⟩
  · rintro (z | z)
    exacts [flat_own z, z.elim]
  · rintro (z | z)
    exacts [kinds_own z, z.elim]
  · obtain ⟨side, i, b⟩ := many_coded (G := G) A code
    obtain ⟨side', i', b'⟩ := added_of one_le_two (Many.Layers.coded G.signer 2) A code
    refine ⟨codes side side', fun u z v => ?_,
      ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one_le_two b).2 _ _ _ _ _ _ _ side' _).1 b'⟩
    rcases z with z | z
    exacts [i u z v, z.elim]
open Many.Layers in
theorem many_key (hG : G.Fit E w) (W σ0) (u m j : ℕ) : Prepared (fun _ : Bytes => true) (keySolver E W σ0 u m j)
    (fun t : Tables G => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) Solver.reading 2 (perMove G w + 3 * (G.L + 7 * m + 4)) 3 :=
  many_lattice hG u (by omega) (toKeyG_eq m W σ0 j) (fresh_keyMake W σ0 j)
    (fun i k => (calls_keyMake W σ0 j i k).mono (by show G.L ≤ _; omega)) fun i out d => (calls_winsOn m i.1 out d).mono (by omega)
open Many.Layers in
theorem many_sis (hG : G.Fit E w) (W) (u m : ℕ) : Prepared (fun _ : Bytes => true) (sisSolver E W u m)
    (fun t : Tables G => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) Solver.reading 2 (perMove G w + 3 * (G.L + 7 * m + 4)) 3 :=
  many_lattice hG u (by omega) (toSisMany_eq m W) (fresh_sisMake W)
    (fun i k => (calls_sisMake W i k).mono (by show G.L ≤ _; omega)) fun i out d => (calls_sisFin m i out d).mono (by omega)
theorem many_cut (E : Fin G.f ↪ Party G) (𝒜 : RangeKeys.Adversary G) (m : ℕ) (h : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) :
    Many.cut m (toMany E 𝒜) = toMany E 𝒜 :=
  Many.Layers.cut_eq m _ fun _ => RangeKeys.leaves_bind (leaves_serve (P := (·.2.2.length ≤ m)) (leaves_any _ fun _ =>
    RangeKeys.leaves_bind (leaves_serve (leaves_serve (h _) _ _) _ _) fun _ h => leaves_any _ fun _ => by exact h) _ _)
    fun _ h => by exact h
theorem solves : Solves :=
  ⟨fun _ => many_cut, fun _ _ E _ hG W σ0 u m => ⟨fun j => Full.after_of E (many_key hG W σ0 u m j), Full.after_of E (many_sis hG W u m)⟩,
    fun _ _ _ _ _ hY W σ0 u m => ⟨fun j => Lists.after_of hY (many_key (Lists.bare_fit hY.base) W σ0 u m j),
      Lists.after_of hY (many_sis (Lists.bare_fit hY.base) W u m)⟩⟩
end RangeKeys.Tight
