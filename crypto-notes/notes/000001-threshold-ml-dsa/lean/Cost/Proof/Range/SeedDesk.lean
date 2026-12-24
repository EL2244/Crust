import Cost.Proof.Range.SeedTools
import Cost.Proof.Range.SeedLaw
/-! # The desk of the layer for seeds -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
open Cost.Nilas (apart_le entries_holds whole_entries)
variable {α β : Type}

/-! ## Steps with the drawn values in the state -/
section
variable {G : Setting} {X : Full.Dealing G}
abbrev Both (G : Setting) (X : Full.Dealing G) := Full.Shown G X × Drawn G X
abbrev Low (G : Setting) (X : Full.Dealing G) := Prog (Move G ⊕ Draw G) (Two Move.Reply (Answer X))
def lift (m : StateT (Full.Shown G X) (Full.Lower G X) α) : StateT (Both G X) (Low G X) α := fun s => (fun r => (r.1.1, r.1.2, r.2)) <$> (m s.1).serve heldBy s.2
theorem lift_bind (m : StateT (Full.Shown G X) (Full.Lower G X) α) (f : α → StateT (Full.Shown G X) (Full.Lower G X) β) : lift (m >>= f) = lift m >>= fun a => lift (f a) :=
  funext fun s => by
    change _ <$> (m s.1 >>= fun r => f r.1 r.2).serve heldBy s.2 = (lift m s >>= fun r => lift (f r.1) r.2)
    simp only [lift, Common.serve_seq, _root_.map_bind, bind_map_left]
theorem lift_each : ∀ (n : ℕ) (f : Fin n → StateT (Full.Shown G X) (Full.Lower G X) α), lift (each n f) = each n fun i => lift (f i)
  | 0, _ => rfl
  | n + 1, f => by simp only [each, lift_bind, lift_each n]; rfl
def still (p : Full.Lower G X α) : StateT (Both G X) (Low G X) α := lift (StateT.lift p)
theorem still_bind (p : Full.Lower G X α) (f : α → Full.Lower G X β) : still (p >>= f) = still p >>= fun a => still (f a) := by
  rw [still, show StateT.lift (σ := Full.Shown G X) (p >>= f) = StateT.lift p >>= fun a => StateT.lift (f a) from funext fun s => by
    simp only [StateT.lift, bind, StateT.bind, pure, Cost.bind_bind]; rfl, lift_bind]; rfl
theorem still_each : ∀ (n : ℕ) (f : Fin n → Full.Lower G X α), still (each n f) = each n fun i => still (f i)
  | 0, _ => rfl
  | n + 1, f => by simp only [each, still_bind, still_each n]; rfl
theorem still_run (p : Full.Lower G X α) (s : Both G X) : still p s = (fun r => (r.1, s.1, r.2)) <$> p.serve heldBy s.2 := by
  change _ <$> (p >>= fun a => pure (a, s.1)).serve heldBy s.2 = _
  simp only [bind_pure_comp, Common.serve_map, Functor.map_map]
theorem still_sample (l : PMF α) : still (G := G) (X := X) (sample l) = StateT.lift (sample l) := rfl
theorem still_own (z : Full.Own G X) (h : ∀ e σ, z ≠ .draw e σ) (s : Both G X) : still (Full.own z) s =
    (fun r => (r.1, s.1, r.2)) <$> (s.2 z).elim ((fun v => (v, update s.2 z (some v))) <$> sample (Full.Own.law z)) fun v => pure (v, s.2) := by
  rw [still_run, Full.own, Common.serve_call]; cases z <;> first | exact absurd rfl (h _ _) | rfl
def shows (e : Label G) (y : RangeKeys.Op × X.Bits × RangeKeys.Op) : StateT (Both G X) (Low G X) Unit := fun s => pure ((), update s.1 e (some y), s.2)
def share (P : Fin G.f ↪ Party G) (e : Label G) (l : Party G) (y : Pair × RangeKeys.Op) (σ : RangeKeys.Op) : StateT (Both G X) (Low G X) RangeKeys.Op :=
  still (Full.own (.bits e y.1)) >>= fun b => still (Full.own (.seed e)) >>= fun u => (fun _ => through P σ u l) <$> shows e (σ, b.1, y.2)
theorem lift_seedShare (P : Fin G.f ↪ Party G) (e : Label G) (l : Party G) (y : Pair × RangeKeys.Op) (s : Both G X) : lift (Full.seedShare P e l y) s =
    (s.1 e).elim (sample (unif RangeKeys.Op)) (fun z => pure z.1) >>= fun σ => share P e l y σ s := by
  have a (σ) : (fun r => (r.1.1, r.1.2, r.2)) <$> (Full.own (.bits e y.1) >>= fun b => Full.own (.seed e) >>= fun u =>
      (pure (through P σ u l, update s.1 e (some (σ, b.1, y.2))) : Full.Lower G X _)).serve heldBy s.2 = share P e l y σ s := by
    change _ = still (Full.own (.bits e y.1)) s >>= fun b => still (Full.own (.seed e)) b.2 >>= fun u => pure (through P σ u.1 l, update u.2.1 e (some (σ, b.1.1, y.2)), u.2.2)
    simp only [still_run, Common.serve_seq, _root_.map_bind, bind_map_left]; rfl
  simp only [lift, Full.seedShare]
  cases s.1 e with
  | none => exact congrArg (Prog.draw _) (funext a)
  | some z => exact a z.1
end

/-! ## The table of cells -/
theorem apart_pair (a b : Val) : Circuit.apart (num 0) (pair a b) = Circuit.apart (num 0) a + Circuit.apart (num 0) b + 1 := by
  rw [Circuit.apart, if_neg nofun]; rfl
theorem apart_over (x : Val) : ∀ (p : List Bool) (t : Val), Circuit.apart (num 0) (t.put p x) + Circuit.apart (num 0) (t.get p) ≤
    Circuit.apart (num 0) t + Circuit.apart (num 0) x + if t.get p = num 0 then p.length else 0
  | [], t => by change Circuit.apart (num 0) x + Circuit.apart (num 0) t ≤ _; omega
  | d :: p, .num n => by
    have := apart_over x p (num 0)
    rw [get_zero, apart_self, if_pos rfl] at this
    have e : (num n).get (d :: p) = num 0 := by cases d <;> exact get_zero p
    rw [e, apart_self, if_pos rfl]
    cases d
    · change Circuit.apart (num 0) (pair ((num 0).put p x) (num 0)) + _ ≤ _ + (p.length + 1); rw [apart_pair, apart_self]; omega
    · change Circuit.apart (num 0) (pair (num 0) ((num 0).put p x)) + _ ≤ _ + (p.length + 1); rw [apart_pair, apart_self]; omega
  | false :: p, .pair a b => by
    have := apart_over x p a
    change Circuit.apart (num 0) (pair (a.put p x) b) + Circuit.apart (num 0) (a.get p) ≤ _ + if a.get p = num 0 then p.length + 1 else 0
    rw [apart_pair, apart_pair]; split_ifs at * <;> omega
  | true :: p, .pair a b => by
    have := apart_over x p b
    change Circuit.apart (num 0) (pair a (b.put p x)) + Circuit.apart (num 0) (b.get p) ≤ _ + if b.get p = num 0 then p.length + 1 else 0
    rw [apart_pair, apart_pair]; split_ifs at * <;> omega
abbrev Value := Blocks × (Fin 17 → Fq)
theorem block_size (x : Sampler.Block) : (code x).size ≤ 130 := Small.out (α := Fin 16 → Fin 256) x
theorem value_size (x : Value) : (code (some x)).size ≤ 1650000 := by
  have a : (code x.1.1).size ≤ 1280 * (656 + 1) + 1 := size_fn fun i => size_fn (b := 130) fun _ => block_size _
  have b : (code x.1.2).size ≤ 1536 * (525 + 1) + 1 := size_fn fun i => size_fn (b := 130) fun _ => block_size _
  have := op_size x.2
  change Nat.size 1 + 1 + ((code x.1.1).size + (code x.1.2).size + 1 + (code x.2).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
theorem fn_holds [Data α] {t : Shape} (h : ∀ x : α, t.Holds (code x)) {n : ℕ} (f : Fin n → α) : (entries n t).Holds (code f) := by
  have := entries_holds h (List.ofFn f); rwa [List.length_ofFn] at this
theorem drawn_holds (x : Value) : drawn.Holds (code x) :=
  have b (y : Sampler.Block) : (bits 129).Holds (code y) := Nat.le_of_succ_le_succ (block_size y)
  ⟨⟨fn_holds (fun y => fn_holds b y) x.1.1, fn_holds (fun y => fn_holds b y) x.1.2⟩,
    fn_holds (fun y : Fq => Nilas.bits_holds (Nat.size_le.2 ((ZMod.val_lt y).trans (by decide)))) x.2⟩
theorem seeded_whole : seeded.whole ≤ 1720000 := by
  have all (a b c : Shape) : (Shape.cell 0 (known (num 1)) (.node (.node a b) c)).whole ≤ a.whole + b.whole + c.whole + 20 := by
    simp only [Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_one]; omega
  have c : (bits 129).whole = 134 := by decide +kernel
  have c' : (bits 23).whole = 28 := by decide +kernel
  refine (all (entries 1280 (entries 5 (bits 129))) (entries 1536 (entries 4 (bits 129))) (entries 17 (bits 23))).trans ?_
  rw [whole_entries, whole_entries, whole_entries, whole_entries, whole_entries, c, c']; decide
variable {F : Form} {V : View F} {K : Keying V.G} {k : ℕ}
abbrev Y (V : View F) (k : ℕ) : Full.Dealing V.G := dealing V.G F.r k
def cells (K : Keying V.G) : Rep (Full.Shown V.G (Y V k)) := fun u t => seeds K u t ∧ (∀ key, (∀ e, ∀ z ∈ u e, key ≠ K.key (e, z.1)) → t.get key.path = num 0) ∧
  Circuit.apart (num 0) t ≤ ∑ e, (u e).elim 0 fun z => Circuit.apart (num 0) (code (some (α := Value) z.2)) + 2000
theorem cells_blank : cells (k := k) K (fun _ => none) (num 0) :=
  ⟨⟨fun _ => get_zero _, fun _ => by rw [get_zero]; exact Nat.zero_le _⟩, fun _ _ => get_zero _, by simp [apart_self]⟩
theorem cells_show {u : Full.Shown V.G (Y V k)} {t : Val} (h : cells K u t) (e : Label V.G) (σ : Fin 17 → Fq) (x : Value) (he : ∀ z ∈ u e, z.1 = σ) :
    cells K (update u e (some (σ, x))) (t.put (K.key (e, σ)).path (code (some x))) := by
  refine ⟨⟨fun y => ?_, fun key => ?_⟩, fun key hk => ?_, ?_⟩
  · rw [get_put]
    by_cases a : y = (e, σ)
    · subst a; rw [if_pos rfl]; simp [seedAt, Option.filter]; rfl
    · rw [if_neg fun z => a (K.inj z)]
      refine (h.1.1 y).trans (congrArg code ?_)
      by_cases a' : y.1 = e
      · have n : σ ≠ y.2 := fun z => a (Prod.ext a' z.symm)
        rw [seedAt, seedAt, a', update_self]
        cases w : u e with
        | none => simp [n, Option.filter]
        | some z => simp [n, Option.filter, he z w]
      · simp only [seedAt, update_of_ne a']
  · rw [get_put]; split_ifs; exacts [⟨rfl, drawn_holds x⟩, h.1.2 key]
  · rw [get_put, if_neg (hk e _ (update_self ..))]
    refine h.2.1 key fun e' z hz => ?_
    by_cases a : e' = e
    · subst a; rw [he z hz]; exact hk e' _ (update_self ..)
    · exact hk e' z ((update_of_ne a ..).trans hz)
  · have o := apart_over (code (some x)) (K.key (e, σ)).path t
    have l := length_path (K.key (e, σ)); have := K.small (e, σ)
    have g := h.1.1 (e, σ)
    have b := h.2.2
    rw [← add_sum_erase _ _ (mem_univ e)] at b ⊢
    rw [update_self, sum_congr rfl fun e' h' => by rw [update_of_ne (ne_of_mem_erase h')]]
    cases w : u e with
    | none => rw [w] at b; simp only [Option.elim_none, Option.elim_some] at b ⊢; split_ifs at o <;> omega
    | some z =>
      have : seedAt u (e, σ) = some z.2 := by simp [seedAt, w, Option.filter, he z w]; rfl
      rw [g, this, if_neg nofun] at o
      rw [w] at b
      have o' : _ + Circuit.apart (num 0) (code (some (α := Value) z.2)) ≤ _ := o
      have b' : _ ≤ Circuit.apart (num 0) (code (some (α := Value) z.2)) + 2000 + _ := b
      simp only [Option.elim_some]; omega
theorem cells_room {u : Full.Shown V.G (Y V k)} {t : Val} (h : cells K u t) : (Shape.table (num 0) seeded).Writes keyBits (num 0) t (#{e | u e ≠ none} * 2 ^ 22) := by
  let key (e : Label V.G) : Val := (u e).elim (num 0) fun z => K.key (e, z.1)
  refine ⟨({e | u e ≠ none} : Finset _).image key, fun x hx _ => (get_zero _).trans (h.2.1 x fun e z hz a => hx (mem_image.2 ⟨e, by simp [show u e = _ from hz], by
    simp only [key, show u e = _ from hz, a]; rfl⟩)).symm, ?_⟩
  have a : ∑ x ∈ ({e | u e ≠ none} : Finset _).image key, (2 * x.size + seeded.whole) ≤ #{e | u e ≠ none} * 1722000 :=
    (sum_le_card_nsmul _ _ 1722000 fun x hx => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 he).2
      have := K.small (e, z.1); have := seeded_whole
      simp only [key, hz, Option.elim]; omega).trans (Nat.mul_le_mul_right _ card_image_le)
  have b : ∑ e, ((u e).elim 0 fun z => Circuit.apart (num 0) (code (some (α := Value) z.2)) + 2000) ≤ #{e | u e ≠ none} * 1652000 := by
    rw [← sum_filter_of_ne (p := fun e => u e ≠ none) fun e _ n z => n (by rw [z]; rfl)]
    exact sum_le_card_nsmul _ _ 1652000 fun e _ => by
      cases u e with
      | none => exact Nat.zero_le _
      | some z => have := apart_le (code (some (α := Value) z.2)) (num 0); have := value_size z.2; simp only [Option.elim]; omega
  have := h.2.2; omega
theorem grew {t₀ t : Val} {m : ℕ} (hg : (Shape.table (num 0) seeded).Writes keyBits t₀ t m) (y : Label V.G × (Fin 17 → Fq)) (x : Value) :
    (Shape.table (num 0) seeded).Writes keyBits t₀ (t.put (K.key y).path (code (some x))) (m + 2 ^ 22) := by
  obtain ⟨S, h4, h5⟩ := hg
  refine ⟨insert (K.key y) S, fun key hk e => ?_, ?_⟩
  · rw [get_put, if_neg fun u : key = K.key y => hk (u ▸ Finset.mem_insert_self _ _)]
    exact h4 key (fun u => hk (Finset.mem_insert_of_mem u)) e
  · have s : ∑ k' ∈ insert (K.key y) S, (2 * k'.size + seeded.whole) ≤ 2 * (K.key y).size + seeded.whole + ∑ k' ∈ S, (2 * k'.size + seeded.whole) := by
      by_cases e : K.key y ∈ S
      · rw [Finset.insert_eq_of_mem e]; omega
      · rw [Finset.sum_insert e]
    have a := apart_from (code (some x)) (K.key y).path t₀ t
    have b := apart_le (code (some x)) (t₀.get (K.key y).path)
    have := value_size x; have := K.small y; have := length_path (K.key y); have := seeded_whole
    omega

variable [Roomy F]
/-! ## The desk -/
/-- What does not change: the parties that fix shares, the tables for the draw of blocks, the table of cells before the move, and a fact on the seeds shown. -/
structure Fixed (K : Keying V.G) (k : ℕ) where (P : Fin V.G.f ↪ Party V.G) (tabs : Val → Prop) (t₀ : Val) (Φ : Full.Shown V.G (Y V k) → Prop)
abbrev bitsOf {e x} : Rep (Full.Own.Ans (.bits e x : Full.Own V.G (Y V k))) := fun b u => u = code (α := Blocks) b.1
def desk (Z : Fixed K k) : Rep (Both V.G (Y V k)) := fun s w => cells K s.1 w.fst ∧ table asCode s.1 w.snd.fst ∧
  table (maybe (table (nums 17))) (fun e => s.2 (.seed e)) w.snd.snd.fst ∧
  table (maybe (table (nums k))) (fun y : Fin F.U × Fin F.N => s.2 (.mask y.1 y.2)) w.snd.snd.snd.fst ∧
  (∀ y : Label V.G × Pair, maybe bitsOf (s.2 (.bits y.1 y.2)) (w.snd.snd.snd.snd.fst.get (code y).path)) ∧
  table (weighed V.G.f) (wts Z.P) w.snd.snd.snd.snd.snd.fst ∧ Z.tabs w.snd.snd.snd.snd.snd.snd
def At (Z : Fixed K k) (i : ℕ) : Rep (Both V.G (Y V k)) := fun s w => desk Z s w ∧ (Shape.table (num 0) seeded).Writes keyBits Z.t₀ w.fst (i * 2 ^ 22) ∧ Z.Φ s.1
instance {Z : Fixed K k} : Grows (At Z) := ⟨fun h e => ⟨h.1, writes_le h.2.1 (Nat.mul_le_mul_right _ e), h.2.2⟩⟩
variable {J : Port (Move V.G ⊕ Draw V.G) (Two Move.Reply (Answer (Y V k)))} {Z : Fixed K k} {v : Val} {c d : Code} {n b m : ℕ}
abbrev keptCode (at' set key d : Code) : Code := orElse (ap .get (.comp at' .snd) (.comp key .fst)) (.pair .snd (.comp .snd .fst))
  (.comp (.pair .snd (.comp set (.pair (ap .put (.comp at' (.comp .snd .fst)) (.pair (.comp key (.comp .fst .fst)) (.pair (.num 1) .snd))) (.comp .snd .fst)))) (.pair .id d))
omit [Roomy F] in
theorem does_kept (z : Full.Own V.G (Y V k)) (hz : ∀ e σ, z ≠ .draw e σ) {r : Rep z.Ans} {key : Val} {at' set kc : Code} {tbl : Val → Val} {put : Val → Val → Val}
    (hk : run lib kc v = pure (key, m)) (sk : key.size ≤ b) (h₁ : ∀ w, ∃ j ≤ 10, run lib at' w = pure (tbl w, j)) (h₂ : ∀ a w, ∃ j ≤ 60, run lib set (pair a w) = pure (put a w, j))
    (get : ∀ s w, desk Z s w → maybe r (s.2 z) ((tbl w).get key.path))
    (puts : ∀ s w x u, desk Z s w → r x u → desk Z (s.1, update s.2 z (some x)) (put ((tbl w).put key.path (pair (num 1) u)) w))
    (same : ∀ a w, (put a w).fst = w.fst) (hd : ∀ s w, desk Z s w → Ex lib 0 J (pair v w) (sample (Full.Own.law z)) r d n) :
    Does J (At Z) v (still (Full.own z)) r (keptCode at' set kc d) (n + 2 * m + 4 * b + 200) 0 := fun s w i u => by
  obtain ⟨j, l, e⟩ := h₁ w
  have look : Ev lib (pair v w) (s.2 z) (maybe r) (ap .get (.comp at' .snd) (.comp kc .fst)) (m + 2 * b + 20) :=
    ⟨(tbl w).get key.path, 1 + j + 1 + (1 + m + 1) + 1 + 2 * key.size + 1, by
      change Prog.bind (Prog.bind (Prog.bind (run lib at' w) _) _) _ = _; rw [e]
      change Prog.bind (Prog.bind (Prog.bind (run lib kc v) _) _) _ = _; rw [hk]; rfl, get s w u.1, by omega⟩
  rw [still_own z hz]
  refine (ex_opt (r' := fun (y : z.Ans × Both V.G (Y V k)) t => r y.1 t.fst ∧ At Z (i + 0) y.2 t.snd)
    (fun o : Option z.Ans => (fun r => (r.1, s.1, r.2)) <$> o.elim ((fun v => (v, update s.2 z (some v))) <$> sample (Full.Own.law z)) fun v => pure (v, s.2))
    look (m' := n + m + 2 * b + 110) (m'' := 5) (c'' := .pair .snd (.comp .snd .fst)) (fun h => ?_) fun y h => ex_pure (x := (y.a, s)) ⟨pair y.w w, 5, rfl, ⟨y.ok, u⟩, le_rfl⟩).mono
    (fun _ _ => id) (show _ ≤ n + 2 * m + 4 * b + 200 by omega)
  rw [Option.elim_none, Functor.map_map]
  refine (Ex.mapBy (m' := m + 2 * b + 100) (hd s w u.1) fun y => ?_).mono (fun _ _ => id) (by omega)
  obtain ⟨j', l', e'⟩ := h₂ ((tbl w).put key.path (pair (num 1) y.w)) w
  have a : Ev lib (pair (pair v w) y.w) () (fun _ t => t = (tbl w).put key.path (pair (num 1) y.w))
      (ap .put (.comp at' (.comp .snd .fst)) (.pair (.comp kc (.comp .fst .fst)) (.pair (.num 1) .snd))) (m + 2 * b + 30) :=
    (((evAfter (c' := .comp .snd .fst) (k := 3) (⟨_, _, e, rfl, l⟩ : Ev lib w () (fun _ t => t = tbl w) at' 10) rfl)).op .put
      ((evAfter (c' := .comp .fst .fst) (k := 3) (⟨_, _, hk, rfl, le_rfl⟩ : Ev lib v () (fun _ t => t = key) kc m) rfl).two
        (rd (x := ()) (r := fun _ t => t = pair (num 1) y.w) (.pair (.num 1) .snd) 4 rfl)) (k := 2 * b) fun _ _ p ⟨_, _, e₁, e₂, e₃⟩ => by
          subst p e₁ e₂ e₃; exact ⟨rfl, Nat.mul_le_mul_left 2 sk⟩).le (by omega)
  refine (((rd (x := ()) (r := fun _ t => t = y.w) .snd 1 rfl).two ((a.two (rd (x := ()) (r := fun _ t => t = w) (.comp .snd .fst) 3 rfl)).comp (m' := 60)
    (e' := ()) (r' := fun _ t => t = put ((tbl w).put key.path (pair (num 1) y.w)) w) fun _ ⟨_, _, e₁, e₂, e₃⟩ => by subst e₁ e₂ e₃; exact ⟨_, _, e', rfl, l'⟩)).as
    fun _ ⟨_, _, e₁, e₂, e₃⟩ => ?_).le (by omega)
  subst e₁ e₂ e₃
  exact ⟨y.ok, puts s w _ _ u.1 y.ok, (same _ w).symm ▸ u.2.1, u.2.2⟩
end Cost.Range.Seeds
