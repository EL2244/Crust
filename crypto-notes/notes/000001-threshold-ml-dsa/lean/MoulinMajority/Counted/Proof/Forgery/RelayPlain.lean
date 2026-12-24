import MoulinMajority.Counted.Proof.Forgery.RelayCall
import MoulinMajority.Counted.Proof.Programs.RelayPlain
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Relay.Whole
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a : Past} {b j n m m' m'' B : ℕ} {t : Shelf G} (k : Kit G)

theorem hash_made : Made 200 fun g => ∀ E δ B f a j n (t : Shelf G) y w u, Big B → shelf a j n t w → sized B y u →
    _root_.Cost.Ex E δ (near false (B + 2 ^ 13) f) (pair w u) (t.answer k (.hash y)) (_root_.Cost.both (secReply (G := G) (.hash y)) (shelf a j n)) g (2 * B + f) := by
  apply Exists.intro; refine ⟨fun E δ B f a j n t y w u g h h' => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ y u := ⟨h'⟩
    have := g.1
    apply exLe
    · apply exMap (r := sized (α := Dig) 520) (ex_pub inferInstance (by omega))
      exact fun z => ev_both (evAs z.a fun _ e => ⟨e, List.length_ofFn⟩) inferInstance
    · omega
  · exact Sized.out.trans (by decide +kernel)
theorem nonce_made : Made 200 fun g => ∀ (E : Library) [Flips E] δ (J : Port _ Even) a j n (t : Shelf G) w, shelf a j n t w →
    _root_.Cost.Ex E δ J w (t.answer k .nonce) (_root_.Cost.both (secReply (G := G) .nonce) (shelf a j n)) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun E _ δ J a j n t w h => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩
    apply exLe
    · apply exMap (r := fun y u => sized 520 y u ∧ y.length = 64)
      · apply exMap inferInstance
        exact fun z => evAs z.a fun _ e => ⟨sized_le (by decide) e, List.length_ofFn⟩
      · exact fun z => ev_both (ev_snd z.ok) inferInstance
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem seed_made : Made 200 fun g => ∀ E δ (J : Port _ Even) a j n (t : Shelf G) w, shelf a j n t w → Room j t →
    _root_.Cost.Ex E δ J w (t.answer k .seed) (_root_.Cost.both (secReply (G := G) .seed) (shelf a j n)) g (2 ^ 11) := by
  apply Exists.intro; refine ⟨fun E δ J a j n t w h r => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩
    exact exLe (exPure (ev_both evCode (ev_name inferInstance (ev_hid inferInstance) r.2.2.2 fun _ e => Sum.inl.inj e ▸ r.2.2.2))) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem enc_step : Made 1500 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ (J : Port _ Even) a j n (t : Shelf G) x w u, shelf a j n t w → Room j t →
    sized (2 ^ 14) x u → _root_.Cost.Ex E δ J (pair w u) (t.answer k (.enc x)) (_root_.Cost.both (secReply (.enc x)) (shelf a j n)) g (2 ^ 18 + 3 * π) := by
  apply Exists.intro; refine ⟨fun E β π L δ J a j n t x w u h r h' => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩
    have M (v : Val) : Ev E v k.m (sized 257) (.num (k.m % 2 ^ 256)) 257 := by
      have := L.caps; rw [Nat.mod_eq_of_lt (by omega)]; exact ev_num _ _ (size_le_of_lt (by omega))
    apply exLe
    · apply Ex.caseSum (r := sized (2 ^ 14)) (s := sized (2 ^ 14)) (r' := _root_.Cost.both (maybe (_root_.Cost.both (sized (2 ^ 14)) cnt)) (shelf a j n))
        (fun x => (t.answer k (.enc x) : Sp (Option (Bytes × ℕ) × Shelf G))) ((ev_snd h').as (Sub.out _))
      · intro z
        apply exIte inferInstance
        · intro _
          apply exMap inferInstance
          intro s
          apply Ev.keep (Ev.want (e := (k.K.enc (k.K.gen (t.seeds z.a)).1 s.a).1) (r := sized (2 ^ 14)) (h := ⟨by
            have := ev_enc (E := E) (v := pair (pair (pair w u) z.w) s.w) (y := (k.K.gen (t.seeds z.a)).1) (x := s.a)
              (ev_key Ev.wantCode (L.short _).1) inferInstance le_rfl
            infer_instance⟩))
          generalize (k.K.enc (k.K.gen (t.seeds z.a)).1 s.a).1 = y
          intro p hp
          have : Has _ y p := ⟨hp⟩
          have K := ev_kem (E := E) (v := pair (pair (pair (pair w u) z.w) s.w) p) (t := t) (e := .inl t.ncts) inferInstance (ev_hid inferInstance) r.2.1
          have K' := ev_set 2 (t' := { t.kem (.inl t.ncts) with ncts := t.ncts + 1 }) K ((ev_next inferInstance r.1).as fun _ => id)
          exact ev_both (evAs (some (y, t.nkems)) (h := Ev.want (r := maybe (_root_.Cost.both (sized (2 ^ 14)) hid)))
            fun _ e => ⟨e.1, e.2.1, sized_le (by decide) e.2.2⟩) (ev_set 3 K'
            ((inferInstance : Ev E _ (update t.cts (z.a, y) (some ((t.cts (z.a, y)).getD t.ncts))) _ _ _).as fun _ => id))
        · exact fun _ => exPure (ev_both Ev.want inferInstance)
      · intro z
        apply exMap inferInstance
        intro s
        apply Ev.keep (ev_enc (y := z.a) (x := s.a) inferInstance inferInstance (by decide))
        generalize k.K.enc z.a s.a = y
        intro p hp
        have : Has (_root_.Cost.both (sized (2 ^ 14)) (sized 258)) y p := ⟨Sub.out (r := _root_.Cost.both (sized (2 ^ 14)) (sized (2 ^ 14))) _ _ (Sub.out _ _ hp)⟩
        exact ev_both (evAs (some (y.1, t.nkems)) (h := Ev.want (r := maybe (_root_.Cost.both (sized (2 ^ 14)) hid)))
          fun _ e => ⟨e.1, e.2.1, sized_le (by decide) e.2.2⟩) (ev_kem inferInstance (ev_open evCode) r.2.1)
    · norm_num [wd_eq, size_lit]; omega
  · have : Sized (.num (k.m % 2 ^ 256)) 257 := ⟨size_le_of_lt (Nat.mod_lt _ (by positivity))⟩
    exact Sized.out.trans (by decide +kernel)
theorem dec_made : Made 200 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] a j n (t : Shelf G) h ct w u u', shelf a j n t w →
    sized 257 h u → sized (2 ^ 14) ct u' → Ev E (pair (pair w u) u') (t.dec k h ct) secret g (2 ^ 16 + 2 * π) := by
  apply Exists.intro; refine ⟨fun E β π L a j n t x ct w u u' h h' h'' => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ x u := ⟨h'⟩; have : Has _ ct u' := ⟨h''⟩
    have D := ev_dec (E := E) (v := pair (pair w u) u') (y := (k.K.gen (t.seeds x)).2) (ct := ct)
      (ev_key (b := 2 ^ 17) Ev.want (L.short _).2) Ev.want
    exact (Ev.caseOption (fun o : Option ℕ => o.elim (Sum.inr (List.ofFn (k.K.dec (k.K.gen (t.seeds x)).2 ct))) Sum.inl)
      (inferInstance : Ev E _ (t.cts (x, ct)) _ _ _) (ev_open evCode) fun z => ev_hid (ev_snd z.ok)).le (by norm_num; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_dec' {β π} [Lends E G k β π] {h ct} (g : Ev E v t (shelf a j n) c m) (g' : Ev E v h (sized 257) c' m') (g'' : Ev E v ct (sized (2 ^ 14)) c'' m'') :
    Ev E v (t.dec k h ct) secret (.comp (dec_made k).code (.pair (.pair c c') c'')) (m + m' + 1 + m'' + 1 + (2 ^ 16 + 2 * π) + 1) :=
  ((g.two g').two g'').comp fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, p''⟩ => e ▸ e' ▸ (dec_made k).spec E β π a j n t h ct _ _ _ p p' p''
theorem outside_made : Made 5000 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ B f a j n (t : Shelf G) h ct y w u₁ u₂ u₃, Big B →
    shelf a j n t w → sized 257 h u₁ → sized (2 ^ 14) ct u₂ → strings B 8 y u₃ → _root_.Cost.Ex E δ (near false (B + 2 ^ 13) f) (pair (pair (pair w u₁) u₂) u₃)
      (t.answer k (.outside h ct y)) (_root_.Cost.both (secReply (.outside h ct y)) (shelf a j n)) g (14 * B + 2 * π + f) := by
  apply Exists.intro; refine ⟨fun E β π L δ B f a j n t x ct y w u₁ u₂ u₃ g h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ x u₁ := ⟨h₁⟩; have : Has _ ct u₂ := ⟨h₂⟩; have : Has _ y u₃ := ⟨h₃⟩
    have := g.1
    apply exLe
    · apply exMap (ex_prf (ev_dec' k inferInstance inferInstance inferInstance) (ev_parts inferInstance g) (by omega))
      exact fun z => ev_both (ev_first (ev_snd z.ok)) inferInstance
    · omega
  · exact Sized.out.trans (by decide +kernel)
theorem run_made : Made 5000 fun g => ∀ E δ B f a j n (t : Shelf G) i y w u₁ u₂, Big B → shelf a j n t w → Room j t → sized 301 i u₁ →
    strings B 8 y u₂ → _root_.Cost.Ex E δ (near false (B + 2 ^ 13) f) (pair (pair w u₁) u₂) (t.answer k (.run i y)) (_root_.Cost.both (secReply (G := G) (.run i y)) (shelf a j n)) g
      (17 * B + f) := by
  apply Exists.intro; refine ⟨fun E δ B f a j n t i y w u₁ u₂ g h r h₁ h₂ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has _ y u₂ := ⟨h₂⟩
    have := g.1
    simp only [Shelf.answer]
    apply exLe
    · apply exKeep (ev_parts (l := y) inferInstance g)
      generalize encode y = y
      intro p hp
      have : Has _ y p := ⟨hp⟩
      apply Ex.caseSum (r' := _root_.Cost.both cnt (shelf a j n)) (fun e : ℕ ⊕ Bytes => e.elim _ _) (ev_entry inferInstance inferInstance)
      · intro z
        apply exPure
        apply Ev.keep (Ev.want (e := (t.made (z.a, y)).getD t.nnames) (r := hid))
        have l := h.made r.2.2.2 (z.a, y)
        generalize (t.made (z.a, y)).getD t.nnames = e at l ⊢
        intro s hs
        have : Has _ e s := ⟨hs⟩
        exact ev_both evCode (ev_set 11 (ev_name (e := .inl e) inferInstance (ev_hid inferInstance) r.2.2.2 fun _ e => Sum.inl.inj e ▸ l)
          ((inferInstance : Ev E _ (update t.made (z.a, y) (some e)) _ _ _).as fun _ p => ⟨p, below_update (x := (z.a, y)) (h.2.2.2.2 11).2 l⟩))
      · intro z
        apply exMap (r := front) (ex_pub inferInstance (by norm_num [wd_eq, size_lit]; omega))
        exact fun s => ev_both evCode (ev_name inferInstance (ev_open (ev_first (ev_snd s.ok))) r.2.2.2 fun _ e => nomatch e)
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem tag_made : Made 5000 fun g => ∀ E δ B f a j n (t : Shelf G) i y w u₁ u₂, Big B → shelf a j n t w → sized 301 i u₁ →
    strings B 8 y u₂ → _root_.Cost.Ex E δ (near false (B + 2 ^ 13) f) (pair (pair w u₁) u₂) (t.answer k (.tag i y))
      (_root_.Cost.both (secReply (G := G) (.tag i y)) (shelf a j n)) g (17 * B + f) := by
  apply Exists.intro; refine ⟨fun E δ B f a j n t i y w u₁ u₂ g h h₁ h₂ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has _ y u₂ := ⟨h₂⟩
    have := g.1
    simp only [Shelf.answer]
    apply exLe
    · apply exKeep (ev_parts (l := y) inferInstance g)
      generalize encode y = y
      intro p hp
      have : Has _ y p := ⟨hp⟩
      apply exKeep (ev_entry (f := t.pairs) (i := i) inferInstance inferInstance)
      generalize (t.pairs i).getD (.inr []) = e
      intro s hs
      have : Has _ e s := ⟨hs⟩
      apply exMap (r := front) (ex_prf inferInstance inferInstance (by omega))
      exact fun z => ev_both ((ev_half (ev_snd z.ok)).as fun _ => sized_le (by decide)) (ev_set 12 (t := t) inferInstance
        ((Ev.want (e := e.elim (fun c => update t.tagged (c, y) true) fun _ => t.tagged) (r := table (sized 2))).as fun _ => id))
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem check_made : Made 5000 fun g => ∀ E δ B f a j n (t : Shelf G) i y τ w u₁ u₂ u₃, Big B → shelf a j n t w → sized 301 i u₁ →
    strings B 8 y u₂ → sized B τ u₃ → _root_.Cost.Ex E δ (near false (B + 2 ^ 13) f) (pair (pair (pair w u₁) u₂) u₃) (t.answer k (.check i y τ))
      (_root_.Cost.both (secReply (G := G) (.check i y τ)) (shelf a j n)) g (17 * B + f) := by
  apply Exists.intro; refine ⟨fun E δ B f a j n t i y τ w u₁ u₂ u₃ g h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has _ y u₂ := ⟨h₂⟩; have : Has _ τ u₃ := ⟨h₃⟩
    have := g.1
    simp only [Shelf.answer]
    apply exLe
    · apply exKeep (ev_parts (l := y) inferInstance g)
      generalize encode y = y
      intro p hp
      have : Has _ y p := ⟨hp⟩
      apply exKeep (ev_entry (f := t.pairs) (i := i) inferInstance inferInstance)
      generalize (t.pairs i).getD (.inr []) = e
      intro s hs
      have : Has _ e s := ⟨hs⟩
      apply exIte inferInstance
      · intro _
        apply exMap (r := front) (ex_prf inferInstance inferInstance (by omega))
        intro z
        have := ev_half (E := E) (v := pair (pair (pair (pair (pair (pair w u₁) u₂) u₃) p) s) z.w) (ev_snd z.ok)
        exact ev_both evCode inferInstance
      · exact fun _ => exPure (ev_both evCode inferInstance)
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem brief_made : Made 6500 fun g => ∀ E δ B f a j n (t : Shelf G) i (b : Bool) y w u₁ u₂ u₃, Big B → shelf a j n t w → sized 301 i u₁ →
    sized 2 b u₂ → strings B 8 y u₃ → _root_.Cost.Ex E δ (near false (B + 2 ^ 13) f) (pair (pair (pair w u₁) u₂) u₃) (t.answer k (.commitHash i b y))
      (_root_.Cost.both (secReply (G := G) (.commitHash i b y)) (shelf a j n)) g (29 * B + f) := by
  apply Exists.intro; refine ⟨fun E δ B f a j n t i b y w u₁ u₂ u₃ g h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has _ b u₂ := ⟨h₂⟩; have : Has _ y u₃ := ⟨h₃⟩
    have := g.1
    apply exLe
    · apply exMap (r := front) (ex_gAt inferInstance (ev_entry inferInstance inferInstance) inferInstance (ev_parts inferInstance g) (by omega)
        (by have := g.2; omega))
      exact fun z => ev_both ((ev_snd z.ok).comp (reads_made.spec E _)) inferInstance
    · have : 2 ^ 18 ≤ B / 64 ∧ 2 ^ 21 ≤ B / 64 ∧ 2 ^ 12 ≤ B / 1024 := by omega
      generalize 2 ^ 18 = x at *; generalize 2 ^ 21 = x at *; generalize 2 ^ 12 = x at *; omega
  · exact Sized.out.trans (by decide +kernel)
theorem pair_made : Made 9000 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ B f a j n (t : Shelf G) h ct i x y w u₁ u₂ u₃ u₄ u₅, Big B →
    shelf a j n t w → Room j t → sized 257 h u₁ → sized (2 ^ 14) ct u₂ → sized 301 i u₃ → strings B 8 x u₄ → strings B 8 y u₅ →
    _root_.Cost.Ex E δ (near false (B + 2 ^ 13) f) (pair (pair (pair (pair (pair w u₁) u₂) u₃) u₄) u₅)
                  (t.answer k (.pair h ct i x y)) (_root_.Cost.both (secReply (.pair h ct i x y)) (shelf a j n)) g (33 * B - 2000 + 2 * π + 2 * f) := by
  apply Exists.intro; refine ⟨fun E β π L δ B f a j n t o ct i x y w u₁ u₂ u₃ u₄ u₅ g h r h₁ h₂ h₃ h₄ h₅ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ o u₁ := ⟨h₁⟩; have : Has _ ct u₂ := ⟨h₂⟩; have : Has _ i u₃ := ⟨h₃⟩
    have : Has _ x u₄ := ⟨h₄⟩; have : Has _ y u₅ := ⟨h₅⟩
    have := g.1
    simp only [Shelf.answer]
    apply exLe
    · apply exKeep (ev_parts (l := x) inferInstance g)
      generalize encode x = x
      intro p hp
      have : Has _ x p := ⟨hp⟩
      apply exKeep (ev_parts (l := y) inferInstance g)
      generalize encode y = y
      intro p' hp'
      have : Has _ y p' := ⟨hp'⟩
      apply exKeep (ev_dec' k (t := t) (h := o) (ct := ct) inferInstance inferInstance inferInstance)
      generalize t.dec k o ct = b
      intro s hs
      have : Has _ b s := ⟨hs⟩
      apply Ex.caseSum (r' := _root_.Cost.both cnt (shelf a j n)) (fun e : ℕ ⊕ Bytes => e.elim _ _) (ev_entry inferInstance inferInstance)
      · intro z
        exact exPure (ev_both evCode (evIte inferInstance (fun _ => ev_pair inferInstance inferInstance r.2.2.1) fun _ =>
          ev_set 10 (ev_pair (e := .inl z.a) inferInstance (ev_hid inferInstance) r.2.2.1)
            ((Ev.want (e := update t.edges ((z.a, x), b, y) true) (r := table (sized 2))).as fun _ => id)))
      · intro z
        apply exBind (r := front) (ex_pub inferInstance (by norm_num only [wd_eq, size_lit, if_false, if_true, Nat.size_zero]; omega))
        intro s₁
        apply exBind (r := front) (ex_prf inferInstance inferInstance (by omega))
        intro s₂
        exact exPure (ev_both evCode (ev_pair inferInstance (ev_open ((((inferInstance : Ev E _ s₁.a front _ _).two (ev_snd s₂.ok)).comp
          fun _ ⟨_, _, e, p, p'⟩ => e ▸ mix_made.spec E _ _ _ _ p p').as fun _ => sized_le (by decide))) r.2.2.1))
    · norm_num only [wd_eq, size_lit, if_false, if_true, Nat.size_zero]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Relay.Whole
