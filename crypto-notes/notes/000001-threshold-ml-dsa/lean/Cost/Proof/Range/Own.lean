import Cost.Proof.Range.Acts
import Cost.Proof.Nilas.Shows
/-! # The own oracles of the simulation, and showing a lot -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure pad loadPad loadPair storePair dig_size vec_size pad_size code_pair code_some code_of_sized wd_pad)
open Cost.Nilas.Core (table_put ev_put code_fst code_snd code_maybe ev_in sized_pair loadMod)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_ff ev_sf)
open Circuit Shape
variable {F : Form} {V : View F} {K : Keying V.G} {α β : Type} {X : Fixed K} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' j j' b : ℕ}

theorem label_size' [h : Roomy F] (e : Fin F.U × Fin F.N × Fin F.Λ) : (code e).size ≤ 540 := by
  obtain ⟨-, -, hN, hU, -, hΛ, -⟩ := h.out
  have a : e.1.val.size ≤ 512 := Nat.size_le.2 (e.1.isLt.trans_le hU)
  have b : e.2.1.val.size ≤ 7 := Nat.size_le.2 (e.2.1.isLt.trans_le hN)
  have c : e.2.2.val.size ≤ 13 := Nat.size_le.2 (e.2.2.isLt.trans_le hΛ)
  change e.1.val.size + 1 + (e.2.1.val.size + 1 + (e.2.2.val.size + 1) + 1) + 1 ≤ _; omega
theorem op_size' (x : Fin 17 → Fq) : (code x).size ≤ 430 := (Small.out x).trans (by decide +kernel)
theorem cover_size' [Roomy F] (x : Vec 6 Fq × Pad F.r.b) : (code x).size ≤ 67600 := by
  have := size_six x.1; have := pad_size (small (F := F)).2.1 x.2; change (code x.1).size + (code x.2).size + 1 ≤ _; omega
theorem drawn_put {T : DrawnAt V.G} {w : Val} (h : drawn T w) (e : Label V.G) :
    (∀ x, drawn (update T (.sealed e) (some x)) (w.put (code (0, e)).path (code (some x)))) ∧
    (∀ x, drawn (update T (.points e) (some x)) (w.put (code (1, e)).path (code (some x)))) ∧
    ∀ x, Little 24 x → drawn (update T (.vec e) (some x)) (w.put (code (2, e)).path (code (some x))) := by
  have key (i k : ℕ) (e' : Label V.G) : code (i, e') = code (k, e) ↔ i = k ∧ e' = e := ⟨fun u => by simpa using code_inj u, fun u => by rw [u.1, u.2]⟩
  have off {i k : ℕ} {e' : Label V.G} (x : Val) (u : i ≠ k ∨ e' ≠ e) : (w.put (code (k, e)).path x).get (code (i, e')).path = w.get (code (i, e')).path := by
    rw [get_put, if_neg fun z => by have := (key ..).1 z; tauto]
  have hit (k : ℕ) (x : Val) : (w.put (code (k, e)).path x).get (code (k, e)).path = x := by rw [get_put, if_pos rfl]
  refine ⟨fun x e' => ?_, fun x e' => ?_, fun x hx e' => ?_⟩ <;> obtain ⟨a, b, c, d⟩ := h e'
  · rw [update_of_ne (a := Own.points e') (by rintro ⟨⟩), update_of_ne (a := Own.vec e') (by rintro ⟨⟩), off _ (.inl one_ne_zero), off _ (.inl two_ne_zero)]
    refine ⟨?_, b, c, d⟩
    by_cases u : e' = e
    · subst u; rw [hit, update_self]
    · rw [off _ (.inr u), update_of_ne fun z => u (Own.sealed.inj z)]; exact a
  · rw [update_of_ne (a := Own.sealed e') (by rintro ⟨⟩), update_of_ne (a := Own.vec e') (by rintro ⟨⟩), off (i := 0) _ (.inl (by decide)), off (i := 2) _ (.inl (by decide))]
    refine ⟨a, ?_, c, d⟩
    by_cases u : e' = e
    · subst u; rw [hit, update_self]
    · rw [off _ (.inr u), update_of_ne fun z => u (Own.points.inj z)]; exact b
  · rw [update_of_ne (a := Own.sealed e') (by rintro ⟨⟩), update_of_ne (a := Own.points e') (by rintro ⟨⟩), off (i := 0) _ (.inl (by decide)), off (i := 1) _ (.inl (by decide))]
    refine ⟨a, b, ?_⟩
    by_cases u : e' = e
    · subst u; rw [hit, update_self]; exact ⟨rfl, fun y hy => Option.some.inj hy ▸ hx⟩
    · rw [off _ (.inr u), update_of_ne fun z => u (Own.vec.inj z)]; exact ⟨c, d⟩
theorem cells_keep {L : Shown V.G} {T : DrawnAt V.G} {t : Val} (h : cellsBy K (L, T) t) {z : Own V.G} (hz : T z = none) (x) : cellsBy K (L, update T z (some x)) t := by
  have same (e) (u : L e ≠ none) : update T z (some x) (.sealed e) = T (.sealed e) := update_of_ne (fun w => h.2.2.1 e u (by subst w; exact hz)) ..
  refine ⟨fun y => (h.1 y).trans (congrArg code ?_), h.2.1, fun e u => ne_of_eq_of_ne (same e u) (h.2.2.1 e u), h.2.2.2⟩
  by_cases u : L y.1 = none
  · simp [cellOf, u]
  · simp only [cellOf, same _ u]
/-- On (a label, the desk'): the value kept under the tag, drawn by `d` if it is missing. -/
abbrev keptCode (tag : ℕ) (d : Code) : Code := orElse (ap .get (.comp .fst (.comp .snd (.comp .snd .snd))) (.pair (.num tag) .fst))
  (.pair .snd (.comp .snd .fst))
  (.comp (.pair .snd (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd (.comp .snd .fst)))
    (.pair (ap .put (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) (.pair (.pair (.num tag) (.comp .fst .fst)) (.pair (.num 1) .snd)))
      (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))) (.pair .id d))
theorem acts_kept [Roomy F] (z : Own V.G) [Data z.Ans] (e : Label V.G) (tag : ℕ) (ht : tag < 4) (good : z.Ans → Prop) {d : Code}
    (hz : ∀ T, held (.inr z) T = (T z).elim ((fun v => (v, update T z (some v))) <$> sample (Own.law z)) fun v => pure (v, T))
    (get : ∀ T w, drawn T w → w.get (code (tag, e)).path = code (T z) ∧ ∀ x ∈ T z, good x)
    (put : ∀ T w x, drawn T w → good x → drawn (update T z (some x)) (w.put (code (tag, e)).path (code (some x))))
    (hd : ∀ u, Ex lib 0 (J X) (pair (code e) u) (sample (Own.law z)) (fun x w => w = code x ∧ good x) d n) :
    Acts X (code e) (own z) (fun x w => w = code x ∧ good x) (keptCode tag d) (n + 2500) 0 := fun s w i u => by
  have l := label_size' e; have st : tag.size ≤ 2 := Nat.size_le.2 ht
  obtain ⟨⟨e₀, p₁, p₂, p₃, p₄⟩, p₅⟩ := u
  have g := get _ _ p₃
  have look : Ev lib (pair (code e) w) (s.2 z) (maybe fun x w => w = code x ∧ good x) (ap .get (.comp .fst (.comp .snd (.comp .snd .snd))) (.pair (.num tag) .fst)) 1110 :=
    ⟨w.snd.snd.fst.get (code (tag, e)).path, 7 + (tag.size + 1 + 1 + 1) + 1 + 2 * (code (tag, e)).size + 1, rfl, by
      rw [g.1]; cases h : s.2 z; exacts [rfl, ⟨rfl, rfl, g.2 _ h⟩], by change _ + 2 * (tag.size + 1 + (code e).size + 1) + 1 ≤ _; omega⟩
  rw [own, lift_low, hz]
  refine (ex_opt (r' := fun (y : z.Ans × Both V) t => (t.fst = code y.1 ∧ good y.1) ∧ At X (i + 0) y.2 t.snd ∧ (0 = 0 → y.2.1 = s.1)) (fun o : Option z.Ans => (fun r => (r.1, s.1, r.2)) <$> o.elim ((fun v => (v, update s.2 z (some v))) <$> sample (Own.law z)) fun v => pure (v, s.2))
    look (m' := n + 1150) (m'' := 5) (c'' := .pair .snd (.comp .snd .fst)) (fun h => ?_) fun y h => Nilas.ex_pure (x := (y.a, s)) ⟨pair y.w w, 5, rfl, ⟨y.ok, ⟨⟨e₀, p₁, p₂, p₃, p₄⟩, p₅⟩, fun _ => rfl⟩, le_rfl⟩).mono
    (fun _ _ => id) (show _ ≤ n + 2500 by omega)
  rw [Option.elim_none, Functor.map_map]
  refine (Ex.mapBy (m' := 1140) (hd _) fun y => ⟨pair y.w (pair w.fst (pair w.snd.fst (pair (w.snd.snd.fst.put (code (tag, e)).path (pair (num 1) y.w)) w.snd.snd.snd))),
    1 + (5 + (7 + (9 + (tag.size + 1 + 3 + 1 + (Nat.size 1 + 1 + 1 + 1) + 1) + 1 + 2 * (code (tag, e)).size + 1 + 9 + 1) + 1) + 1) + 1, rfl,
    ⟨y.ok, ⟨⟨rfl, cells_keep p₁ h _, p₂, by have := put _ _ _ p₃ y.ok.2; rw [y.ok.1]; exact this, p₄⟩, p₅⟩, fun _ => rfl⟩, ?_⟩).mono (fun _ _ => id) (by omega)
  change _ + (_ + (_ + (_ + _ + _ + 2 * (tag.size + 1 + (code e).size + 1) + _ + _ + _) + _) + _) + _ ≤ _; rw [Nat.size_one]; omega

/-! ## Draws -/
section
variable [Roomy F] {Q : Type} {R : Q → Type} {P : Port Q R}
theorem field_made (k : ℕ) (hk : k ≤ 1536) : Made 200 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) u, Ex lib 0 P u (sample (unif (Fin k → Fq))) asCode c 500000 := by
  have := sized_num hk
  apply Exists.intro
  refine ⟨fun Q R P u => ?_, ?_⟩
  · have := up_of hk lib
    exact ((inferInstance : Ex lib 0 P u (sample (unif (Fin k → Fq))) (table (sized _)) _ _).recode fun z => (ev_id z.ok).store).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem padDraw_made (b : ℕ) (hb : b ≤ 16) : Made 300 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) u, Ex lib 0 P u (sample (unif (Pad b))) asCode c 500000 := by
  have := sized_num (Nat.pow_le_pow_right two_pos hb)
  apply Exists.intro
  refine ⟨fun Q R P u => ?_, ?_⟩
  · have := up_of (Nat.pow_le_pow_right two_pos hb) lib
    exact ((inferInstance : Ex lib 0 P u (sample (unif (Pad b))) (table (sized _)) _ _).recode fun z => (ev_id z.ok).store (N := 6 * 256)).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ex_two {A B : Type} [Data A] [Data B] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {_ : Fintype (A × B)} {_ : Nonempty (A × B)} {u}
    (h : ∀ u, Ex lib 0 P u (sample (unif A)) asCode c n) (h' : ∀ u, Ex lib 0 P u (sample (unif B)) asCode c' n') :
    Ex lib 0 P u (sample (unif (A × B))) asCode (.comp (.comp (.pair (.comp .snd .fst) .snd) (.pair .id c')) (.pair .id c)) (n + n' + 11) := by
  rw [unif_pair]
  refine Ex.alike (alike_bind _ _) ((ex_then (h u) fun x => Ex.alike (alike_map _ _) (Ex.mapBy (m' := 5) (h' _) fun y =>
    ⟨pair x.w y.w, 5, rfl, by rw [x.ok, y.ok]; rfl, le_rfl⟩)).mono (fun _ _ => id) (by omega))
theorem sealed_made' : Made 1500 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) u, Ex lib 0 P u (sample (unif (Dig × Vec 6 Fq × Pad F.r.b))) asCode c 1100000 :=
  ⟨_, fun Q R P u => (ex_two (fun u => ((bytes_fixed 64).spec lib 0 Q R P u).mono (fun _ _ p => p.1) le_rfl)
    fun u => ex_two ((field_made (6 * 256) le_rfl).spec Q R P) ((padDraw_made _ (small (F := F)).2.1).spec Q R P)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem dealt_size' (x : Dealt) : (code x).size ≤ 32500 := (Small.out x).trans (by decide +kernel)
theorem points_made' : Made 1000 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) u, Ex lib 0 P u (sample (unif (Fin F.G.f → Dealt))) asCode c 43000000 := by
  have hf := (small (F := F)).2.2.2.2.2
  have := sized_num hf
  apply Exists.intro
  refine ⟨fun Q R P u => ?_, ?_⟩
  · have := up_of hf lib
    have one (u) : Ex lib 0 P u (sample (unif Dealt)) (sized 32500) _ _ :=
      (ex_two ((field_made 17 (by decide)).spec Q R P) ((field_made (5 * 256) (by decide)).spec Q R P)).mono (fun x _ p => ⟨p, p ▸ dealt_size' x⟩) le_rfl
    exact ((inferInstance : Ex lib 0 P u (sample (unif (Fin F.G.f → Dealt))) (table (sized _)) _ _).recode fun z => (ev_id z.ok).store).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem lot_made' : Made 61000 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) {V : View F} (e : Label V.G) w,
    Ex lib 0 P (pair (code e) w) (sample (lotLaw e.2.2)) (fun x u => u = code x ∧ Little 24 x) c (2 ^ 30 + 500000) := by
  have hk : F.ks ≤ 2 ^ 13 := (Roomy.out (F := F)).2.2.2.2.2.2.1
  have := sized_num hk
  apply Exists.intro
  refine ⟨fun Q R P {V} e w => ?_, ?_⟩
  · have a : Ev lib (pair (code e) w) e.2.2.val (sized 540) (.comp .snd (.comp .snd .fst)) 5 :=
      ⟨_, _, rfl, ⟨rfl, le_trans (by change _ ≤ _ + (_ + (code e.2.2).size + 1) + 1; change (code e.2.2).size ≤ _; omega) (label_size' e)⟩, le_rfl⟩
    have b := ev_num (E := lib) (v := pair (code e) w) F.ks 15 (Nat.succ_le_succ (Nat.size_le.2 (by omega)))
    have test : Ev lib (pair (code e) w) (e.2.2.val < F.ks) (sized 2) _ _ := inferInstance
    rw [lotLaw, apply_ite sample]
    exact ((ex_if test (fun _ => share_made.spec Q R P _) fun _ => nonce_made.spec Q R P _).recode fun z => storePair.spec lib 24 z.a z.w z.ok).mono
      (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
end
variable [Roomy F]
theorem acts_sealed (e : Label V.G) : Acts (α := Dig × Cover V.G) X (code e) (own (.sealed e)) asCode (keptCode 0 (sealed_made' (F := F)).code) 1200000 0 :=
  (acts_kept (.sealed e) e 0 (by decide) (fun _ => True) (fun _ => rfl) (fun T w h => ⟨(h e).1, fun _ _ => trivial⟩) (fun T w x h _ => (drawn_put h e).1 x)
    fun u => (sealed_made'.spec _ _ _ _).mono (fun _ _ p => ⟨p, trivial⟩) le_rfl).mono (fun _ _ p => p.1) (by omega) le_rfl
theorem acts_points (e : Label V.G) : Acts (α := Fin V.G.f → Dealt) X (code e) (own (.points e)) asCode (keptCode 1 (points_made' (F := F)).code) 43003000 0 :=
  (acts_kept (.points e) e 1 (by decide) (fun _ => True) (fun _ => rfl) (fun T w h => ⟨(h e).2.1, fun _ _ => trivial⟩) (fun T w x h _ => (drawn_put h e).2.1 x)
    fun u => (points_made'.spec _ _ _ _).mono (fun _ _ p => ⟨p, trivial⟩) le_rfl).mono (fun _ _ p => p.1) (by omega) le_rfl
theorem acts_vec (e : Label V.G) : Acts (α := Pair) X (code e) (own (.vec e)) (fun (x : Pair) w => w = code x ∧ Little 24 x) (keptCode 2 (lot_made' (F := F)).code) (2 ^ 30 + 503000) 0 :=
  (acts_kept (.vec e) e 2 (by decide) (Little 24) (fun _ => rfl) (fun T w h => (h e).2.2) (fun T w x h p => (drawn_put h e).2.2 x p)
    fun u => lot_made'.spec _ _ _ e u).le (by omega) le_rfl
omit [Roomy F] in
/-- A call below, from its code. -/
theorem acts_ask (x : ToSigner V.G ⊕ Own V.G) (y : ToSigner V.G ⊕ Side V.G) (e : Two ShortLived.Move.Reply Own.Ans x = LowsAt V.G y) {r : Rep (Two ShortLived.Move.Reply Own.Ans x)}
    (h : ∀ T, held x T = (fun a => (cast e.symm a, T)) <$> call (R := LowsAt V.G) y) (hr : ∀ a w, w = code a ∧ w.size ≤ 2 ^ 17 → r (cast e.symm a) w) :
    Acts X (code y) (StateT.lift (call x)) r (.pair (.comp .ask .fst) .snd) ((code y).size + (J X).fee y + 4) 0 := fun s w i u => by
  rw [lift_low, h]
  exact ⟨Sim.ask (J := J X) (x := y) rfl fun a t p => Sim.ret ⟨⟨hr a t p, u, fun _ => rfl⟩, by change 1 + (code y).size + 1 + 1 + 1 + (0 + _) ≤ _; omega⟩⟩
omit [Roomy F] in
theorem acts_signer (m : ToSigner V.G) : Acts X (pair (num 0) (code m)) (signer m) (sized (2 ^ 17)) (.pair (.comp .ask .fst) .snd)
    ((code m).size + (J X).fee (.inl m) + 6) 0 :=
  (acts_ask (.inl m) (.inl m) rfl (fun _ => rfl) fun _ _ => id).le (by change 1 + _ + 1 + _ + 4 ≤ _; omega) le_rfl
theorem acts_cm (e : Label V.G) (op) : Acts X (pair (num 1) (code (0, e, op))) (α := Dig) (own (.cm e op)) asCode (.pair (.comp .ask .fst) .snd) (63 * X.γ + 1100) 0 :=
  (acts_ask (.inr (.cm e op)) (.inr (.cm e op)) rfl (fun _ => rfl) fun _ _ p => p.1).le (by
    have := label_size' e; have := op_size' op
    change 2 + (1 + ((code e).size + (code op).size + 1) + 1) + 1 + (X.γ * ((1 + ((code e).size + (code op).size + 1) + 1) / 1088 + 2) + 61 * X.γ) + 4 ≤ _
    rw [Nat.div_eq_of_lt (by omega)]; omega) le_rfl
theorem acts_pad (e : Label V.G) (d) : Acts X (pair (num 1) (code (2, e, d))) (α := Cover V.G) (own (.pad e d)) asCode (.pair (.comp .ask .fst) .snd) (63 * X.γ + 1200) 0 :=
  (acts_ask (.inr (.pad e d)) (.inr (.pad e d)) rfl (fun _ => rfl) fun _ _ p => p.1).le (by
    have := label_size' e; have := dig_size d; have s : Nat.size 2 = 2 := by decide
    change 2 + (Nat.size 2 + 1 + ((code e).size + (code d).size + 1) + 1) + 1 + (X.γ * ((Nat.size 2 + 1 + ((code e).size + (code d).size + 1) + 1) / 1088 + 2) + 61 * X.γ) + 4 ≤ _
    rw [Nat.div_eq_of_lt (by omega)]; omega) le_rfl
end Cost.Range
