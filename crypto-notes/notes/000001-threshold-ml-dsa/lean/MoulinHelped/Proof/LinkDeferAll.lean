import MoulinHelped.Proof.ByteSpent
import MoulinHelped.Proof.LinkDeferBase
import MoulinHelped.Proof.LinkDeferSim
open Common Common.Hop MoulinMajority.Linking MoulinMajority.Linking.Defer MoulinMajority.Linking.Guess
noncomputable section
namespace MoulinHelped.Linking.Defer
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {S : List (ℕ × Bytes)} {F : List (Place × Stated × ℕ)}

variable (k : Kit G) (t : HiddenStore G)
def Step (ε : ℝ≥0∞) (p : Lv (α × HiddenStore G)) (p' : Sh (α × HiddenStore G)) : Prop :=
  ∀ T T' (W : α × HiddenStore G → LP Bool) (W' : α × HiddenStore G → RP Bool) (d : ℝ≥0∞), Tabs t.disclosed t.fixed T T' →
    (∀ a s T T', Tabs s.disclosed s.fixed T T' → lazy lv (W (a, clear s)) T true ≤ lazy rv (W' (a, s)) T' true + d) →
    lazy lv (p.via (two mixL) >>= W) T true ≤ lazy rv (p'.via (two mix) >>= W') T' true + (d + ε)
variable {t} {ε : ℝ≥0∞}
theorem step_of {q : Lv β} {q' : Sh β} (a : Sim t.disclosed t.fixed q q') (f : β → α × HiddenStore G) {p p'}
    (e : p = (fun b => ((f b).1, clear (f b).2)) <$> q) (e' : p' = f <$> q')
    (keep : ∀ b, (f b).2.fixed = t.fixed ∧ t.disclosed ⊆ (f b).2.disclosed := by exact fun _ => ⟨rfl, fun _ h => h⟩) : Step t ε p p' :=
  fun T T' W W' d h ih => by
  rw [e, e', Hop.via_map, Hop.via_map, map_eq_bind, map_eq_bind f, then_assoc, then_assoc]
  exact (a T T' _ _ d h fun b T T' h => ih _ _ T T' ((keep b).1 ▸ h.mono (keep b).2)).trans (add_le_add le_rfl le_self_add)
theorem step_now (a : α) (s : HiddenStore G) (keep : s.fixed = t.fixed ∧ t.disclosed ⊆ s.disclosed := by exact ⟨rfl, fun _ h => h⟩) :
    Step t ε (pure (a, clear s)) (pure (a, s)) := step_of (.pure ()) (fun _ => (a, s)) rfl rfl fun _ => keep
theorem step_here {p p'} (a : α) (s : HiddenStore G) (e' : p' = pure (a, s)) (e : p = pure (a, clear s))
    (keep : s.fixed = t.fixed ∧ t.disclosed ⊆ s.disclosed := by exact ⟨rfl, fun _ h => h⟩) : Step t ε p p' := e ▸ e' ▸ step_now a s keep
theorem step_map {q : Lv β} {q' : Sh β} (a : Sim t.disclosed t.fixed q q') (g : β → α) :
    Step t ε ((fun b => (g b, clear t)) <$> q) ((fun b => (g b, t)) <$> q') := step_of a (fun b => (g b, t)) rfl rfl
theorem step_drawn {q : Lv Stream} {q' : Sh Stream} (a : Sim t.disclosed t.fixed q q') (h : Bool) :
    Step t ε (drawn (clear t) h q) (t.drawn h q') := by unfold drawn HiddenStore.drawn; exact step_map a _
theorem first (rare : SpentRare) {x : Place} {h : Bool} (p : Point x h) (e : F.lookup x = none) {P : LP Bool} {P' : RP Bool} {T T' d}
    (a : Tabs S F T T') (go : ∀ T T' u, Tabs S F T T' → T (la x) = some u → lazy lv P T true ≤ lazy rv P' T' true + d) :
    lazy lv P T true ≤ lazy rv P' T' true + (d + .ofReal (1 / 2 ^ 3000)) := by
  cases eu : T (la x) with
  | some u => exact (go T T' u a eu).trans (add_le_add le_rfl le_self_add)
  | none =>
    have eu' := (a.free x e).1.symm.trans eu
    rw [← fill_true P eu, ← fill_true P' eu', ← add_assoc, ← avg_plus]
    have r := rare (modulus h) (by cases h; exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self])
    refine le_trans ?_ (add_le_add le_rfl ((avg_event (unif Stream) _).trans_le r))
    refine le_trans (avg_le_avg fun u _ => ?_) (avg_sum (unif Stream) _ _).le
    by_cases c : Stream.Spent (modulus h) u
    · exact le_add_left ((PMF.coe_le_one _ _).trans_eq (if_pos c).symm)
    · exact le_add_right (go _ _ u (a.put_first e eu' u fun _ => ⟨fun b q => q.one p ▸ c, p.ne⟩) (put_self T (la x) u))
theorem step_marks (rare : SpentRare) {x : Place} {h : Bool} (p : Point x h) (g : Stream → α) (blind : ∀ u v, g (Byte.swap h u v) = g u) :
    Step t (.ofReal (1 / 2 ^ 3000)) ((g ·, clear t) <$> own x) ((g ·, t) <$> call (Cell.own x)) := by
  intro T T' W W' d a ih
  have go (T T') (u : Stream) (a : Tabs t.disclosed t.fixed T T') (eu : T (la x) = some u) (eu' : T' (.inl (.own x)) = some u) :
      lazy lv (two mixL (.inl (.own x)) >>= fun u => W (g u, clear t)) T true ≤
        lazy rv (two mix (.own x) >>= fun u => W' (g u, t)) T' true + d := by
    have e (v) : g (mix (.own x) u v) = g u := by rw [p.mix, blind]
    exact (read_two eu _ _ fun v _ => congrArg (W ⟨·, clear t⟩) (e v)).trans_le ((ih _ t T T' a).trans
      (add_le_add (read_two eu' _ _ fun v _ => congrArg (W' ⟨·, t⟩) (e v)).ge le_rfl))
  cases e : t.fixed.lookup x with
  | some y =>
    obtain ⟨b, u, v, -, -, -, -, eu, -, eu'⟩ | ⟨_, _, _, _, _, -, b, c, -⟩ := a.held x y e
    exacts [(go T T' u a eu eu').trans (add_le_add le_rfl le_self_add), (p.ne ⟨b, c⟩).elim]
  | none => exact first rare p e a fun T T' u a eu => go T T' u a eu ((a.free x e).1.symm.trans eu)
theorem step_draws (rare : SpentRare) {x : Place} {h : Bool} (p : Point x h) :
    Step t (.ofReal (1 / 2 ^ 3000)) (drawn (clear t) h (own x)) (t.draws x h) := by
  intro T T' W W' d a ih
  let f (u : Stream) := W (fun i => Stream.draw u (modulus h) i, clear t)
  have read (T : LT) (u v) (eu : T (la x) = some u) (ev : T (lb x) = some v) (full : ¬ Stream.Spent (modulus h) u) (r : ∀ n, v n < modulus h) :
      lazy lv (two mixL (.inl (.own x)) >>= f) T true = lazy lv (W (v, clear t)) T true := by
    refine ((old eu _).trans (old ev _)).trans ?_
    show lazy lv (f (mix (.own x) u v)) T true = _
    rw [p.mix, Byte.swap_eq full r]
    exact congrArg (fun v => lazy lv (W (v, clear t)) T true) (funext (Byte.fill_draw u r))
  cases e : t.fixed.lookup x with
  | some y =>
    obtain ⟨b, u, v, rfl, p', full, r, eu, ev, -⟩ | ⟨_, _, _, _, _, -, b, c, -⟩ := a.held x y e
    · obtain rfl := p.one p'
      simp only [HiddenStore.draws, e]
      exact (read T u v eu ev full r).trans_le ((ih _ t T T' a).trans (add_le_add le_rfl le_self_add))
    · exact (p.ne ⟨b, c⟩).elim
  | none =>
    simp only [HiddenStore.draws, e]; split_ifs with c
    · exact step_drawn (sim_own t fun _ l => l.elim (fun b => absurd (b.1.symm.trans c.1) (by decide)) (·.2.2.2 c.2)) h T T' W W' d a ih
    · have late : Late t.disclosed x := p.imp (fun b => ⟨b.1, b.2.1⟩) fun ⟨b, sp, y, i, _, j⟩ =>
        ⟨b, j ▸ (input_label i).2.1, j ▸ (input_label i).2.2, fun m => c ⟨b, m⟩⟩
      let R (v : Drawn) := W' (v, { t with fixed := t.fixed ++ [(x, .draws (modulus h) v, 0)] })
      refine first (P := two mixL (.inl (.own x)) >>= f) (P' := .draw (HiddenStore.flat h) R) rare p e a fun T T' u a eu => ?_
      obtain ⟨ev, full⟩ := (a.unread x e late).1 h p
      rw [← fill_true _ ev, lazy_drawn, ← avg_plus]
      refine le_trans (le_of_eq (congrArg (avg · _) p.spare)) (avg_le_avg fun v m => ?_)
      refine (read _ u v ((put_ne _ _ (by simp)).trans eu) (put_self T (lb x) v) (full u eu) (Byte.flat_lt m)).trans_le ?_
      exact ih v { t with fixed := t.fixed ++ [(x, .draws (modulus h) v, 0)] } _ _ (a.add_draws e p late eu (Byte.flat_lt m))
theorem step_dith {c : ℕ} {y : List Bytes} (r : Row) (s : c ∉ t.disclosed.map (·.1)) (e : t.fixed.lookup (dp c (encode y) 0) = none) :
    Step t ε ((fun v => (ditherOf r (nth v), clear t)) <$> each 8 fun j => own (dp c (encode y) j))
      ((fun d => (d, { t with fixed := t.fixed ++ (Disclosure.dither y r d).points c })) <$>
        sample ((unif (Fin 8 → Stream)).map fun v => ditherOf r (nth v))) := by
  intro T T' W W' d a ih
  have inj : Injective fun j : Fin 8 => dp c (encode y) j := fun a b e => Fin.ext (dp_inj a.2 b.2 e).2.2
  let R (v : Pair) := W' (v, { t with fixed := t.fixed ++ (Disclosure.dither y r v).points c })
  refine le_trans ?_ (add_le_add (lazy_drawn _ R T').ge le_self_add)
  have new (j : Fin 8) : T (la (dp c (encode y) j)) = none := (a.unread _ ((a.group _ _ _ j.2).2 e)
    (.inr ⟨rfl, show label "dither" ≠ _ by decide +kernel, show label "dither" ≠ _ by decide +kernel, s⟩)).2 ⟨rfl, rfl⟩
  rw [fills _ inj new, Hop.via_map, map_eq_bind, then_assoc]
  refine (avg_le_avg fun w _ => (reads _ (fun _ ⟨_, p⟩ => p.ne ⟨rfl, rfl⟩) w (puts_at inj w T) _).trans_le (ih _
    { t with fixed := t.fixed ++ (Disclosure.dither y r (ditherOf r (nth w))).points c } _ _ (a.add_dith r e new w))).trans ?_
  rw [avg_plus]
  refine add_le_add (le_of_eq ((joint (unif (Fin 8 → Stream)) (fun v => ditherOf r (nth v))
    fun v w => lazy rv (R v) (put T' (.inl (.dither (c, encode y) r v)) w) true).trans ?_)) le_rfl
  exact congrArg _ (funext fun v => fill_true (ν := rv) (R v) (a.dith c _ r v e))
theorem level_step (rare : SpentRare) (x : SecretCall G) :
    Step t ((!Sec.isOra x).toNat * .ofReal (1 / 2 ^ 3000)) (level k 6 (clear t) x) (plain k t x) := by
  have one : ((!false).toNat * ENNReal.ofReal (1 / 2 ^ 3000) : ℝ≥0∞) = .ofReal (1 / 2 ^ 3000) := by
    simp only [Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
  cases x with
  | ask f => exact step_of (sim_ask t f) (·, t) (Hop.via_map ..) rfl
  | hash y => exact step_map (sim_pub (.hash y)) List.ofFn
  | hedge | source => exact step_now () t
  | nonce => exact step_map (.draw _) List.ofFn
  | seed => exact step_now _ { t with names := t.names ++ [.inl t.names.length] }
  | enc h =>
    rcases h with h | h
    · simp only [level, plain, HiddenStore.answer]
      by_cases c : t.cts.length < k.m ∧ k.host h = h
      · rw [if_pos c, if_pos (show (clear t).cts.length < k.m ∧ _ from c)]; exact step_of (.draw _) _ rfl rfl
      · rw [if_neg c, if_neg (show ¬ ((clear t).cts.length < k.m ∧ _) from c)]; exact step_now _ t
    · exact step_of (.draw (unif Coins)) _ rfl rfl
  | pair h ct n x y =>
    simp only [level, plain, HiddenStore.answer, show (clear t).kems = t.kems from rfl]
    cases t.kems.getD n (.inr []) with
    | inr a =>
      refine step_of ((sim_kem (.inr a) x).bind fun u => (sim_kem (t.dec k h ct) y).bind fun v => .pure (xor64 u v))
        (fun e => (t.pairs.length, { t with pairs := t.pairs ++ [.inr e] })) ?_ ?_ <;>
        simp only [map_eq_bind, then_assoc] <;> rfl
    | inl a =>
      by_cases c : ∃ c, t.dec k h ct = .inl c ∧ ((c, encode y), .inl a, encode x) ∈ t.edges
      · dsimp only; rw [if_pos c, if_pos (show ∃ c, (clear t).dec k h ct = .inl c ∧ _ ∈ (clear t).edges from c)]; exact step_here _ _ rfl rfl
      · dsimp only; rw [if_neg c, if_neg (show ¬ ∃ c, (clear t).dec k h ct = .inl c ∧ _ ∈ (clear t).edges from c)]; exact step_here _ _ rfl rfl
  | outside h ct y => exact step_map (sim_kem _ y) _
  | run n y =>
    simp only [level, plain, HiddenStore.answer, show (clear t).pairs = t.pairs from rfl]
    cases t.pairs.getD n (.inr []) with
    | inr b =>
      exact step_of (sim_pub (.prf b (label "run") (encode y)))
        (fun u => (t.names.length, { t with names := t.names ++ [.inr (Stream.read u 0 64)] })) rfl rfl
    | inl c => exact step_here _ _ rfl rfl
  | tag n y => exact step_of (sim_echo (clear t) _ y) _ rfl rfl
  | check n y τ =>
    simp only [level, plain, HiddenStore.answer, show (clear t).pairs = t.pairs from rfl, show (clear t).tagged = t.tagged from rfl,
      show ¬ 6 < 5 by decide, if_false]
    split_ifs
    · exact step_now _ t
    · refine step_of (sim_echo t (t.pairs.getD n (.inr [])) y) (fun u => (decide (τ = u.read 0 32), t)) ?_ rfl
      cases t.pairs.getD n (.inr []) <;> rfl
  | commitHash n key y =>
    refine step_map (sim_g t _ _ y fun c _ _ l => l.elim (fun a => absurd a.1 (show (2 : Fin 3) ≠ 1 by decide)) fun a => ?_) _
    cases key
    exacts [a.2.2.1 rfl, a.2.1 rfl]
  | onlinePad n y h =>
    simp only [level, plain, HiddenStore.answer, show (clear t).pairs = t.pairs from rfl]
    cases t.pairs.getD n (.inr []) with
    | inr b => exact step_drawn (sim_pub _) h
    | inl c =>
      rw [show Sec.isOra (.onlinePad n y h : SecretCall G) = false from rfl, one]
      exact step_draws (x := (1, c, label "pad", encode (y ++ [le 8 (modulus h)]))) rare (.inl ⟨rfl, rfl, y, rfl⟩)
  | draws n x =>
    simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl]
    cases e : x.input with
    | none => exact step_now _ t
    | some y =>
      cases t.names.getD n (.inr []) with
      | inr b => exact step_drawn (sim_g t (.inr b) y.1 y.2 fun _ e => nomatch e) _
      | inl c =>
        rw [show Sec.isOra (.draws n x : SecretCall G) = false from rfl, one]
        exact step_draws (x := (2, c, label y.1, encode y.2)) rare (.inr ⟨rfl, x, y, e, rfl, rfl⟩)
  | dither n y r =>
    simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl]
    generalize t.names.getD n (.inr []) = e
    split_ifs with c
    · obtain ⟨c, rfl, s, f⟩ := c
      rw [encode_append] at f
      simp only [gAt, HiddenStore.gAt, encode_append]; exact step_dith r s f
    · intro T T' W W' d a
      refine step_map (.each fun j => sim_g t e _ _ fun b m f l => c ⟨b, m, l.elim (fun a => absurd a.1 (show (2 : Fin 3) ≠ 1 by decide))
        (·.2.2.2), ?_⟩) _ T T' W W' d a
      rw [encode_append] at f ⊢; exact (a.group b _ j j.2).1 f
  | wideMask => exact step_map (.draw _) id
  | disclose n l =>
    simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl, lt_irrefl, if_false]
    cases t.names.getD n (.inr []) with
    | inr b => exact step_now _ t
    | inl c =>
      simp only [show (clear t).disclosed = t.disclosed from rfl]
      cases t.disclosed.lookup c with
      | some x => exact step_here _ _ rfl rfl ⟨List.append_nil _, List.subset_append_left _ _⟩
      | none =>
        exact step_of (.draw (unif (Fin 64 → Fin 256)))
          (fun v => (List.ofFn v, { t with disclosed := t.disclosed ++ [(c, List.ofFn v)], fixed := t.fixed ++ [] })) rfl rfl
          fun _ => ⟨List.append_nil _, List.subset_append_left _ _⟩
  | refused n x =>
    rw [show Sec.isOra (.refused n x : SecretCall G) = false from rfl, one]
    rcases x with x | ⟨y, h⟩
    · simp only [level, plain, HiddenStore.answer, show (clear t).names = t.names from rfl]
      cases e : x.input with
      | none => exact step_now _ t
      | some y =>
        cases t.names.getD n (.inr []) with
        | inr b => exact step_map (sim_g t (.inr b) y.1 y.2 fun _ e => nomatch e) _
        | inl c => exact step_marks (x := (2, c, label y.1, encode y.2)) rare (.inr ⟨rfl, x, y, e, rfl, rfl⟩) _ (Byte.refused_swap _)
    · simp only [level, plain, HiddenStore.answer, show (clear t).pairs = t.pairs from rfl]
      cases t.pairs.getD n (.inr []) with
      | inr b => exact step_map (sim_pub _) _
      | inl c =>
        exact step_marks (x := (1, c, label "pad", encode (y ++ [le 8 (modulus h)]))) rare (.inl ⟨rfl, rfl, y, rfl⟩) _ (Byte.refused_swap _)
def Rel (s : HiddenStore G × Log) (T : LT) (t : HiddenStore G × Log) (T' : RT) : Prop := s = (clear t.1, t.2) ∧ Tabs t.1.disclosed t.1.fixed T T'
theorem priced (rare : SpentRare) :
    Priced lv rv (fun x s => (noted k (level k 6) x s).via (two mixL)) (fun x s => (noted k (plain k) x s).via (two mix)) Rel (!Sec.isOra ·) (.ofReal (1 / 2 ^ 3000)) := by
  rintro x _ T t T' W W' d ⟨rfl, a⟩ ih
  have e (r) : t.2.note k (clear t.1) x r = t.2.note k t.1 x r := by cases x <;> rfl
  unfold noted
  beta_reduce
  rw [Hop.via_map, Hop.via_map, map_eq_bind, map_eq_bind _ (Prog.via ..), then_assoc, then_assoc]
  exact level_step k rare x T T' _ _ d a fun r s T T' b => e r ▸ ih r _ T (s, _) T' ⟨rfl, b⟩
end MoulinHelped.Linking.Defer
namespace MoulinHelped.Linking
open Shared.Games
theorem deferred_of (rare : SpentRare) : Deferred := fun G k C N c => by
  have := counted_chance (by positivity) (Defer.priced k rare) (l := Log.verdict) (l' := Log.verdict) (fun _ _ _ _ _ r => r.1 ▸ rfl)
    (unif (Party G → Dig)) (fun x h => (k.K.gen (x h)).1) (fun x => ({ seeds := x }, {})) (fun x => ({ seeds := x }, {}))
    (fun _ => ⟨rfl, ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ e => (nomatch e),
      fun _ _ _ => ⟨fun _ _ => ⟨rfl, fun _ e => nomatch e⟩, fun _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => iff_of_true rfl rfl⟩⟩) C N c
  rw [mul_one_div, ← Defer.chance_two Defer.mixL_law, ← Defer.chance_two Defer.mix_law] at this; exact this
theorem deferred : Deferred := deferred_of Byte.spent_rare
end MoulinHelped.Linking
