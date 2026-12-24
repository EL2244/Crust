-- Counterpart under static corruption: `MoulinHelped.Proof.LinkDeferAll`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkDeferFall
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Defer
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinMajority.Linking.Guess
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} (k : Kit G) {t : HiddenStore G}

theorem two_low (c : ℕ) (w y : Bytes) : ¬ Top (2, c, w, y) := fun a => by
  rcases a with a | a | ⟨a, -⟩
  exacts [absurd a (show (2 : Fin 4) ≠ 0 by decide), absurd a (show (2 : Fin 4) ≠ 3 by decide), absurd a (show (2 : Fin 4) ≠ 1 by decide)]
theorem gAt_left (c : ℕ) (w : String) (y : List Bytes) : gAt 6 (clear t) (.inl c) w y = own (2, c, label w, encode y) := clear_own (two_low _ _ _)
theorem shown_two {c : ℕ} {w y : Bytes} (h : ¬ t.Shown (2, c, w, y)) : c ∉ t.disclosed.map (·.1) := fun m => h (.inl ⟨rfl, m⟩)
theorem elim_twins {γ : Type} {R : α → β → Prop} (o : Option γ) {a b} {f : γ → Sh α} {f' : γ → Sh β} (h : Twins R a b)
    (h' : ∀ g, Twins R (f g) (f' g)) : Twins R (o.elim a f) (o.elim b f') := by
  cases o
  exacts [h, h' _]
theorem step_here (hd : Heads t) {ε p p'} (a : α) (s : HiddenStore G) (e' : p' = pure (a, s)) (e : p = pure (a, clear s))
    (keep : Follows t s := by exact .same rfl (fun _ h => h) fun _ h => h) : Step t ε p p' := e ▸ e' ▸ step_now hd a s keep
theorem level_step (hd : Heads t) (rare : SpentRare) (x : SecretCall G) :
    Step t ((!Sec.isOra x).toNat * .ofReal (1 / 2 ^ 3000)) (level k 6 (clear t) x) (plain k t x) := by
  have one : ((!false).toNat * ENNReal.ofReal (1 / 2 ^ 3000) : ℝ≥0∞) = .ofReal (1 / 2 ^ 3000) := by
    simp only [Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
  cases x with
  | ask f => exact step_of hd (sim_ask hd f) (·, t) (congrArg (fun q : Lv f.Ans => (·, clear t) <$> q) (askAt_six _ f)) rfl
  | hash y => exact step_map hd (sim_pub (.hash y)) List.ofFn
  | hedge y n => exact step_now hd () { t with hedge := (y, n) }
  | source h => exact step_now hd () (HiddenStore.source { t with owner := some h })
  | nonce => exact step_twins hd (.fresh _ fun x => ⟨congrArg _ (clear_note ..), follows_note .refl ..⟩)
  | seed => exact step_twins hd (.ret ⟨congrArg _ (clear_note { t with names := t.names ++ [.inl t.names.length], namesOf := t.namesOf ++ [t.owner] } ..),
      follows_note (.same rfl (fun _ m => m) fun _ m => m) ..⟩)
  | enc h =>
    refine step_twins hd ?_
    rcases h with h | key
    · simp only [plain, HiddenStore.answer]
      refine elim_twins t.owner (.ret ⟨rfl, .refl⟩) fun g => .draw _ fun m => .ret ?_
      by_cases c : t.May k g h
      · simp only [if_pos c, if_pos (show (clear t).May k g h from c)]
        exact ⟨congrArg _ (clear_note { t with kems := _, cts := _, caps := _ } ..), follows_note (.same rfl (fun _ m => m) fun _ m => m) ..⟩
      · simp only [if_neg c, if_neg (show ¬ (clear t).May k g h from c)]
        exact ⟨congrArg _ (clear_note ..), follows_note .refl ..⟩
    · exact .draw _ fun m => .ret ⟨congrArg _ (clear_note { t with kems := _ } ..), follows_note (.same rfl (fun _ m => m) fun _ m => m) ..⟩
  | pair h ct n x y =>
    have K (e y) : Sim t.Shown (low t) (cells (HiddenStore.kemAt { clear t with pairsOf := t.pairsOf ++ [some h] } e y))
      (HiddenStore.kemAt { t with pairsOf := t.pairsOf ++ [some h] } e y) := sim_kem hd e y
    simp only [level, plain, HiddenStore.answer]
    rw [show HiddenStore.hiddenKem { clear t with pairsOf := (clear t).pairsOf ++ [some h] } n = t.hiddenKem n from rfl,
      show HiddenStore.hiddenKem { t with pairsOf := t.pairsOf ++ [some h] } n = t.hiddenKem n from rfl]
    cases t.hiddenKem n with
    | none =>
      refine step_of hd ((K (t.kems.getD n (.inr [])) x).bind fun u => (K (t.dec k h ct) y).bind fun v => .pure (xor64 u v))
        (fun e => (t.pairs.length, { t with pairsOf := t.pairsOf ++ [some h], pairs := t.pairs ++ [.inr e] })) ?_ ?_ <;>
        simp only [cells, map_eq_bind, then_assoc, Hop.via_bind] <;> rfl
    | some a =>
      by_cases c : ∃ c, t.dec k h ct = .inl c ∧ c ∉ t.shownKems ∧ ((c, encode y), .inl a, encode x) ∈ t.edges
      · dsimp only; rw [if_pos c, if_pos (show ∃ c, (clear t).dec k h ct = .inl c ∧ c ∉ (clear t).shownKems ∧ _ ∈ (clear t).edges from c)]
        exact step_here hd _ _ rfl rfl
      · dsimp only; rw [if_neg c, if_neg (show ¬ ∃ c, (clear t).dec k h ct = .inl c ∧ c ∉ (clear t).shownKems ∧ _ ∈ (clear t).edges from c)]
        refine step_of hd (K (t.dec k h ct) y) (fun v => (t.pairs.length, { t with
          pairsOf := t.pairsOf ++ [some h], pairs := t.pairs ++ [.inl a], edges := t.edges ++ [((a, encode x), t.dec k h ct, encode y)]
          halves := t.halves ++ [(a, v.read 0 64)] })) ?_ ?_ <;>
          simp only [cells, map_eq_bind, then_assoc, Hop.via_bind] <;> rfl
  | outside h ct y => exact step_of hd (sim_kem hd (t.dec k h ct) y) (fun u => (u.read 0 64, t)) (Hop.via_map ..) rfl
  | run n y =>
    simp only [level, plain, HiddenStore.answer, show (clear t).pairs = t.pairs from rfl, show (clear t).shownPairs = t.shownPairs from rfl]
    have out {e q'} (a : Sim t.Shown (low t) (pairAt 6 (clear t) e "run" (encode y)) q') {ε} : Step t ε
        ((fun u => ((clear t).names.length, { clear t with
          names := (clear t).names ++ [.inr (u.read 0 64)], namesOf := (clear t).namesOf ++ [(clear t).pairsOf.getD n none] })) <$> pairAt 6 (clear t) e "run" (encode y))
        ((t.names.length, ·) <$> (fun u => { t with names := t.names ++ [.inr (u.read 0 64)], namesOf := t.namesOf ++ [t.pairsOf.getD n none] }) <$> q') :=
      step_of hd a (fun u => (t.names.length, { t with names := t.names ++ [.inr (Stream.read u 0 64)], namesOf := t.namesOf ++ [t.pairsOf.getD n none] })) rfl
        (by simp only [map_eq_bind, then_assoc]; rfl)
    cases t.pairs.getD n (.inr []) with
    | inr b =>
      rw [if_neg (by rintro ⟨_, ⟨⟩, -⟩)]
      exact out (by rw [pairAt_right]; exact sim_ask hd (.prf _ _ _))
    | inl c =>
      by_cases u : c ∈ t.shownPairs.map (·.1)
      · rw [if_neg (by rintro ⟨_, ⟨⟩, a⟩; exact a u)]
        dsimp only; rw [if_pos u]
        exact out (by rw [pairAt_left]; exact sim_top hd (.inr (.inr ⟨rfl, rfl⟩)))
      · rw [if_pos ⟨c, rfl, u⟩]
        dsimp only; rw [if_neg u, if_neg u]
        exact step_here hd _ _ rfl rfl
  | tag n y => exact step_of hd (sim_echo hd _ y) _ rfl rfl
  | check n y τ =>
    simp only [level, plain, HiddenStore.answer, show (clear t).pairs = t.pairs from rfl, show (clear t).tagged = t.tagged from rfl,
      show (clear t).shownPairs = t.shownPairs from rfl, show ¬ 6 < 5 by decide, if_false]
    split_ifs
    · exact step_now hd _ t
    · exact step_of hd (sim_prf hd (t.pairs.getD n (.inr [])) y) (fun u => (decide (τ = u.read 0 32), t)) (Hop.via_map ..) rfl
  | commitHash n key y =>
    refine step_map hd (sim_g hd _ _ y fun c _ _ l => l.2.elim (fun a => absurd a.1 (show (2 : Fin 4) ≠ 1 by decide)) fun a => ?_) _
    cases key
    exacts [a.2.2 rfl, a.2.1 rfl]
  | onlinePad n y h =>
    simp only [level, plain, HiddenStore.answer, show (clear t).pairs = t.pairs from rfl]
    cases t.pairs.getD n (.inr []) with
    | inr b => rw [pairAt_right]; exact step_drawn hd (sim_ask hd (.prf _ _ _)) h
    | inl c =>
      have p : Point (1, c, label "pad", encode (y ++ [le 8 (modulus h)])) h := .inl ⟨rfl, rfl, y, rfl⟩
      rw [show Sec.isOra (.onlinePad n y h : SecretCall G) = false from rfl, one, pairAt_left, clear_own p.top]
      exact step_draws hd rare p
  | draws n x =>
    simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl]
    cases e : x.input with
    | none => exact step_now hd _ t
    | some y =>
      cases t.names.getD n (.inr []) with
      | inr b => exact step_drawn hd (sim_g hd (.inr b) y.1 y.2 fun _ e => nomatch e) _
      | inl c =>
        rw [show Sec.isOra (.draws n x : SecretCall G) = false from rfl, one, Option.elim_some, gAt_left]
        exact step_draws (x := (2, c, label y.1, encode y.2)) hd rare (.inr ⟨rfl, x, y, e, rfl, rfl⟩)
  | dither n y r =>
    simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl]
    generalize t.names.getD n (.inr []) = e
    split_ifs with c
    · obtain ⟨c, rfl, s, f⟩ := c
      rw [encode_append] at f
      simp only [gAt_left, encode_append]; exact step_dith hd r s f
    · intro T T' W W' d a
      refine step_map hd (.each fun j => sim_g hd e _ _ fun b m f l => c ⟨b, m, shown_two l.1, ?_⟩) _ T T' W W' d a
      rw [encode_append] at f ⊢
      exact (low_at dp_samp.top).symm.trans ((a.group b _ j j.2).1 ((low_at dp_samp.top).trans f))
  | wide n =>
    simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl]
    generalize t.names.getD n (.inr []) = e
    split_ifs with c
    · obtain ⟨c, rfl, s, f⟩ := c
      rw [wp_eq] at f
      simp only [gAt_left, wp_eq]; exact step_wide hd s f
    · intro T T' W W' d a
      refine step_map hd (.each fun j => sim_g hd e _ _ fun b m f l => c ⟨b, m, shown_two l.1, ?_⟩) _ T T' W W' d a
      rw [wp_eq] at f ⊢
      exact (low_at wp_samp.top).symm.trans ((a.four b j j.2).1 ((low_at wp_samp.top).trans f))
  | disclose n l =>
    simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl, lt_irrefl, if_false, List.flatMap_nil, List.append_nil]
    cases t.names.getD n (.inr []) with
    | inr b => exact step_now hd _ t
    | inl c =>
      simp only [show (clear t).disclosed = t.disclosed from rfl]
      cases t.disclosed.lookup c with
      | some x => exact step_here hd _ _ rfl rfl (.same rfl (List.subset_append_left _ _) fun _ m => m)
      | none => exact step_twins hd (.fresh _ fun x => ⟨rfl, .same rfl (List.subset_append_left _ _) fun _ m => m⟩)
  | refused n x =>
    rw [show Sec.isOra (.refused n x : SecretCall G) = false from rfl, one]
    rcases x with x | ⟨y, h⟩
    · simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl]
      cases e : x.input with
      | none => exact step_now hd _ t
      | some y =>
        cases t.names.getD n (.inr []) with
        | inr b => exact step_map hd (sim_g hd (.inr b) y.1 y.2 fun _ e => nomatch e) _
        | inl c =>
          rw [Option.elim_some, gAt_left]
          exact step_marks (x := (2, c, label y.1, encode y.2)) hd rare (.inr ⟨rfl, x, y, e, rfl, rfl⟩) _ (Byte.refused_swap _)
    · simp only [level, plain, HiddenStore.answer, show (clear t).pairs = t.pairs from rfl]
      cases t.pairs.getD n (.inr []) with
      | inr b => rw [pairAt_right]; exact step_map hd (sim_ask hd (.prf _ _ _)) _
      | inl c =>
        have p : Point (1, c, label "pad", encode (y ++ [le 8 (modulus h)])) h := .inl ⟨rfl, rfl, y, rfl⟩
        rw [pairAt_left, clear_own p.top]
        exact step_marks hd rare p _ (Byte.refused_swap _)
  | fall h set pads => exact step_twins hd (fall_twins h)
def Rel (s : HiddenStore G × Log) (T : LT) (t : HiddenStore G × Log) (T' : RT) : Prop := s = (clear t.1, t.2) ∧ Tied t.1 T T'
theorem priced (rare : SpentRare) :
    Priced lv rv (fun x s => (noted k (level k 6) x s).via (two mixL)) (fun x s => (noted k (plain k) x s).via (two mix)) Rel (!Sec.isOra ·) (.ofReal (1 / 2 ^ 3000)) := by
  rintro x _ T t T' W W' d ⟨rfl, a⟩ ih
  have e (r) : t.2.note k (clear t.1) x r = t.2.note k t.1 x r := by cases x <;> rfl
  unfold noted
  beta_reduce
  rw [Hop.via_map, Hop.via_map, map_eq_bind, map_eq_bind _ (Prog.via ..), then_assoc, then_assoc]
  exact level_step k a.2 rare x T T' _ _ d a.1 fun r s T T' b => e r ▸ ih r _ T (s, _) T' ⟨rfl, b⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Defer
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Shared.Games MoulinMajority.Linking.Guess
theorem deferred_of (rare : SpentRare) : Deferred := fun G k C N c => by
  have := counted_chance (by positivity) (Defer.priced k rare) (l := Log.verdict) (l' := Log.verdict) (fun _ _ _ _ _ r => r.1 ▸ rfl)
    (unif (Party G → Common.Dig)) (fun x h => (k.K.gen (x h)).1) (fun x => ({ seeds := x }, {})) (fun x => ({ seeds := x }, {}))
    (fun _ => ⟨rfl, ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ e => (nomatch e),
      fun _ _ _ => ⟨fun _ _ => ⟨rfl, fun _ e => nomatch e⟩, fun _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => iff_of_true rfl rfl, fun _ _ _ => rfl,
      fun _ _ _ => iff_of_true rfl rfl⟩, fun _ _ _ e => nomatch e⟩) C N c
  rw [mul_one_div, ← Defer.chance_two Defer.mixL_law, ← Defer.chance_two Defer.mix_law] at this; exact this
theorem deferred : Deferred := deferred_of Byte.spent_rare
end MoulinHelped.Adaptive.OnBytes.Linking
