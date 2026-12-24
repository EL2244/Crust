import Gyre.Keyed.Quantum.Proof.SplitHops
import Gyre.Keyed.Quantum.Proof.SplitReal
import Gyre.Keyed.Quantum.Proof.KeptDeal
import Gyre.Keyed.Quantum.Proof.FollowBase
import Gyre.Keyed.Quantum.Proof.FollowTop
/-! # Splits: on fixed tables the real parties are those of game 0 until a clash -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Function Prog Finset
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {m : Mem p π} {b : Book p.N π}

abbrev No : Prop := (0 : Stage) = 3
theorem look_zero (all : Prop) (ha : all) (ν ν' : ℕ → Digest) (m : Mem p π) {x : In p π} (hx : isNonce (.inr x) = false) :
    look z ν all No m x = spread' z ν' (.inl x) := by
  obtain rfl := eq_true ha
  rw [show No = False from eq_false (by decide)]
  cases x <;> first | (cases hx; done) | simp only [look, spread', true_or, if_false]
theorem rd_zero (m m' : Mem p π) (x : In p π) : rd T z ν No m x = rd T z ν No m' x := by
  unfold rd
  cases e : isNonce (.inr x)
  · rw [look_zero True trivial ν ν m e, look_zero True trivial ν ν m' e]
  · cases x <;> first | rfl | cases e
theorem walk_zero (m m' : Mem p π) (c : Code p π α) (b l) : walk T z ν No m c b l = walk T z ν No m' c b l := by
  unfold walk; congr 1; funext x s
  rcases x with x | x
  · rfl
  · simp only [hostC, rd_zero m m']
theorem hand_walk (m : Mem p π) (c : Code p π α) (s) : onT T (c.serve (hand z (fun x => spread' z ν (.inl x)) fun n _ _ _ => pure (ν n)) s) =
    walk T z ν No m c s.1 s.2 := by
  unfold onT walk
  rw [via_hand]; congr 1; funext x s
  rcases x with x | x
  · rfl
  · have (y : In p π) (hy : isNonce (.inr y) = false) : (spread' z ν (.inl y)).via (Q' := Empty) (R' := Nil) (fun x => pure (T x)) = pure (rd T z ν No m y) := by
      rw [← look_zero True trivial ν ν m hy]; exact onT_look ..
    cases x <;> first | rfl | (simp only [hand]; rw [this _ rfl]; rfl)
theorem walk_log (I) (c : Code p π α) (b l) : walk T z ν I m c b l = (fun y => (y.1, y.2.1, y.2.2 ++ l)) <$> walk T z ν I m c b [] := by
  suffices ∀ l₀, walk T z ν I m c b (l₀ ++ l) = (fun y => (y.1, y.2.1, y.2.2 ++ l)) <$> walk T z ν I m c b l₀ from this []
  unfold walk
  induction c using Prog.induction_do generalizing b with
  | hp a => exact fun _ => rfl
  | hs β q k ih => exact fun l₀ => congrArg (Prog.draw q) (funext fun a => ih a b l₀)
  | hc x k ih =>
    intro l₀
    rcases x with x | x
    · simp only [serve_seq, serve_call, hostC, bind_map_left, _root_.map_bind, ih]
    · simp only [serve_seq, serve_call, hostC, pure_bind]
      rw [← ih]; cases x <;> rfl
/-- The code gives `a` and changes neither the book nor the list. -/
def Mute (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (m : Mem p π) (b : Book p.N π) (c : Code p π α) (a : α) : Prop :=
  ∀ l, walk T z ν No m c b l = pure (a, b, l)
theorem Mute.step {c : Code p π α} {a} (h : Mute T z ν m b c a) (f : α → Code p π β) (l) : walk T z ν No m (c >>= f) b l = walk T z ν No m (f a) b l := by
  have := h l
  unfold walk at this ⊢; rw [serve_seq, this, pure_bind]
theorem Mute.ask (x : In p π) (h : ∀ y, x ≠ .hash y := by simp) : Mute T z ν m b (ask x) (rd T z ν No m x) := fun l => by
  cases x <;> first | rfl | exact (h _ rfl).elim
theorem Mute.map {c : Code p π α} {a} (h : Mute T z ν m b c a) (f : α → β) : Mute T z ν m b (f <$> c) (f a) := fun l => h.step _ l
theorem Mute.each {n} {f : Fin n → Code p π α} {a} (h : ∀ i, Mute T z ν m b (f i) (a i)) : Mute T z ν m b (each n f) a :=
  fun l => serve_each_pure _ _ fun i => h i l
theorem Mute.link {i : Party p} (hi : i ∉ p.C) (j) : Mute T z ν m b (use (.link i j)) (linkOf z b i j) := fun l => by
  simp only [walk, use, serve_call, hostC, service, serveWith, linkOf, if_neg hi]
  split_ifs <;> rfl
variable (enc : Use × Digest → Bytes)
theorem rest_eq {x : Proc p π} (hx : x.party ∉ p.C) (M o sid k l) : walk T z ν No m (dealRest enc x M o sid k) b l = walk T z ν No m (do
    let s ← each p.N fun l => spread (rows x.job M) <$> ask (.stream (k.1 l) sid x.party l)
    let q : Rows p (Poly p) := fun t => through (listed M) x.party (s · t)
    let (w, d) ← parcels x sid M o k fun l t => (q t).at l - s l t
    let h : Head p := ⟨d, values (listed M) x.party (header (rows x.job M) q (← gamma sid x.party d)).sigma⟩
    let σ ← signOn enc x.party .header (.head sid x.party h)
    pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
      batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => (q t).at x.party } : Proc p π))) b l := by
  have st := Mute.each (T := T) (z := z) (ν := ν) (m := m) (b := b) fun l => (Mute.ask (.stream (k.1 l) sid x.party l)).map (spread (p := p) (rows x.job M))
  unfold dealRest parcels
  dsimp only
  rw [(Mute.each (a := fun l => (M l).elim (linkOf z b x.party l) fun a => if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else linkOf z b x.party l) fun l => by
      rcases M l with _ | a <;> rcases o l x.party with _ | t
      exacts [.link hx l, .link hx l, .link hx l, fun _ => rfl]).step, (Mute.each fun l => .ask (.kappa (k.1 l) sid x.party l)).step, st.step, st.step, LawfulMonad.bind_assoc]
  generalize (fun l => spread (p := p) (rows x.job M) (rd T z ν No m (.stream (k.1 l) sid x.party l))) = s
  let W := parcelV T z ν No m b x sid M o k fun l t => (through (listed M) x.party (s · t)).at l - s l t
  rw [(Mute.each (a := W) fun l => ?_).step, (Mute.each (a := W) fun l => ?_).step, bind_map_left]
  all_goals unfold W parcelV
  all_goals rcases hM : M l with _ | a
  all_goals try exact fun _ => rfl
  all_goals by_cases e : l = x.party
  all_goals simp only [e, Option.filter, ne_eq, not_true, not_false_eq_true, decide_false, decide_true, if_true, Bool.false_eq_true, if_false, Option.bind,
    Option.elim]
  all_goals try exact fun _ => rfl
  · have : Mute T z ν m b (if (o l x.party).isSome then pure (some (π.wrap a.2 (k.2 l))) else use (.link x.party l))
        (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else linkOf z b x.party l) := by split; exacts [fun _ => rfl, .link hx l]
    intro l'
    rw [this.step]
    cases (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else linkOf z b x.party l) with
    | none => rfl
    | some e => exact ((Mute.ask (.kappa (k.1 l) sid x.party l)).step _ _).trans (((Mute.ask (.mask _ e.2 e.1 sid x.party l _)).map _).step _ _)
  · simp only [hM]
    cases (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else linkOf z b x.party l) with
    | none => exact fun _ => rfl
    | some e => exact ((Mute.ask (.mask _ e.2 e.1 sid x.party l _)).map _).map _
variable (T z) (ω : Late.Draws (kinds p π)) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def Near₀ (u : Real p π) (v : Mem p π × Log p π) : Prop := v.1.state = u.1 ∧ v.1.book = u.2.1 ∧ v.2 ⊆ u.2.2
theorem clash_sub {l l' : Log p π} (h : Clash l) (s : l ⊆ l') : Clash l' :=
  let ⟨a, ha, e⟩ := h; ⟨a, s ha, e.imp_right fun ⟨b, hb, e⟩ => ⟨b, s hb, e⟩⟩
theorem cp_maps {γ : Type} {P : β → γ → Prop} (c : Shut α) {f : α → β} {g : α → γ} (h : ∀ a, P (f a) (g a)) : Cp P (f <$> c) (g <$> c) :=
  Cp.same c fun a => .pure (h a)
theorem move_zero (hω : Injective ω.2) (mv) (u : Real p π) (v : Mem p π × Log p π) (h : Near₀ u v) (S : Sound T z (nth ω.2) No enc v.1 v.2) :
    Cp (fun r r' => Clash r.2.2.2 ∨ r.1 = r'.1 ∧ Near₀ r.2 r'.2) (onT T (hostZ z enc mat Γ H E ω.2 (.inr mv) u))
      (onT T (moveAt 0 z ω enc mat Γ H E mv v.1 v.2)) := by
  obtain ⟨s, b, lr⟩ := u
  obtain ⟨m, l⟩ := v
  obtain ⟨rfl, rfl, hl⟩ : m.state = s ∧ m.book = b ∧ l ⊆ lr := h
  have app {a : Log p π} {l lr : Log p π} (h : l ⊆ lr) : a ++ l ⊆ a ++ lr := List.append_subset.2 ⟨List.subset_append_left _ _, List.Subset.trans h (List.subset_append_right _ _)⟩
  simp only [hostZ, hostOpen]
  rcases deal_cases mv m.state with ⟨n, M, a, o, c, x, rfl, hr, hx⟩ | hd
  swap
  · have : ∃ f : _ → List (Address p), moveAt 0 z ω enc mat Γ H E mv m l = (fun y => (y.1.1.1, { m with state := y.1.1.2, book := y.2, opened := f y }, y.1.2)) <$>
        inside z (nth ω.2) No m (logged (drive enc mat Γ H E z.public mv m.state) l) := by
      unfold moveAt
      split
      · rename_i hr hx
        rcases hd _ _ _ _ rfl with h | h
        exacts [by simp [h] at hr, by simp [Move.proc, h] at hx]
      · exact ⟨_, rfl⟩
    obtain ⟨f, this⟩ := this
    rw [this, moveG_other _ _ _ _ _ _ _ _ _ hd, onT_map, onT_map, hand_walk m, onT_inside, walk_log _ _ _ lr, walk_log _ _ _ l]
    simp only [Functor.map_map]
    exact Cp.same _ fun y => .pure (.inr ⟨rfl, rfl, rfl, app hl⟩)
  have F := S.procs n x hx
  obtain ⟨l₁, e₁, a₁⟩ := gives_checkList (T := T) (z := z) (ν := nth ω.2) (inlaid := No) (m := m) (b := m.book) enc c F.honest.1 M a o []
  rw [moveG_deal _ _ _ _ _ _ _ _ _ hr hx, onT_bind, hand_walk m, walk_log, e₁]
  simp only [moveAt, Move.proc, hr, hx, dealAt]
  rw [onT_bind, onT_inside, walk_log, e₁]
  by_cases ok : listV T z enc m.book c x M a o
  swap
  · rw [if_neg ok]; exact .pure (.inr ⟨rfl, rfl, rfl, List.Subset.trans hl (List.subset_append_right _ _)⟩)
  rw [if_pos ok] at a₁ ⊢
  generalize hs : T.hash (.list x.task M {y | (o y.1 y.2).isSome}) = sid
  show Cp _ (onT T ((if _ then _ else _) >>= _)) (onT T (drawn _ >>= _))
  split
  · rename_i hu
    obtain ⟨y, hy⟩ := hu
    have hc : Clash (l₁ ++ lr) := by
      by_contra hc
      obtain ⟨⟨hb, hM, -⟩, -⟩ := ok
      obtain ⟨b₀, hb₀, e⟩ := Option.map_eq_some_iff.1 hy.2.2
      obtain ⟨n', hn', F'⟩ := S.fine hy.1
      have := (Node.list.inj (same hc (List.mem_append_right _ (hl (F'.listed b₀ hb₀).1))
        (List.mem_append_left _ (by rw [show b₀.sid = sid from e, ← hs]; exact a₁.2.1 _ (by simp))))).2.1
      have h₂ := (F'.listed b₀ hb₀).2.1
      rw [this, hy.2.1, hM] at h₂
      have : nth ω.2 n = nth ω.2 n' := by rw [← F.honest.2.2, ← F'.honest.2.2]; exact (Prod.mk.inj (Option.some.inj h₂)).1
      simp only [nth, F.honest.2.1, F'.honest.2.1, dif_pos] at this
      cases Fin.mk.inj (hω this)
      cases hx.symm.trans hn'; rw [hb] at hb₀; cases hb₀
    refine Cp.of_leaves _ (Q := fun r => Clash r.2.2.2) (fun k => ?_) fun _ _ h => .inl h
    show Leaves _ (onT T (_ <$> _))
    rw [onT_map, hand_walk m, walk_log, Functor.map_map]
    exact Late.leaves_seq (leaves_all _ fun _ => trivial) fun _ _ => clash_sub hc (List.subset_append_right _ _)
  · have dr (a : Address p) : onT T (drawn a) = pure (T.keys a) := rfl
    rw [onT_bind, onT_bind, dr, pure_bind, pure_bind, onT_bind]
    refine Cp.right _ fun w => ?_
    rw [onT_bind, onT_inside, walk_zero _ m, onT_map, hand_walk m, rest_eq enc F.honest.1, walk_log _ _ _ (l₁ ++ lr), walk_log _ _ _ (l₁ ++ l)]
    simp only [Functor.map_map, bind_map_left]
    refine Cp.same _ fun y => ?_
    refine Cp.pure (.inr ⟨rfl, ?_, rfl, app (app hl)⟩)
    simp only [hr]
theorem coupled_right {R : α → β → Prop} {S : β → Prop} {l : PMF α} {l' : PMF β} (h : Coupled R 1 0 l l') (hS : ∀ b ∈ l'.support, S b) :
    Coupled (fun a b => R a b ∧ S b) 1 0 l l' := fun F F' h1 hF => by
  have := h F (fun b => if S b then F' b else 1) h1 fun a b r => by split; exacts [hF a b ⟨r, ‹_›⟩, h1 a]
  rwa [mean_congr _ fun b hb => if_pos (hS b hb)] at this
theorem zero_le_game (he : Injective enc) (hω : Injective ω.2) (𝒜 : Adversary p π) (NG N : ℕ) :
    mean (fixed T ((𝒜 z.public).serve (hostZ z enc mat Γ H E ω.2) .start)) (fun y => Common.ind (RealWins H E NG N y ∧ ¬ Clash y.2.2.2)) ≤
      mean (fixed T ((𝒜 z.public).serve (host 0 z ω enc mat Γ H E) (.empty, []))) fun y => Common.ind (Wins H E NG N y.1 y.2) := by
  rw [fixed_serve, fixed_serve]
  have c := coupled_until (h := fun x u => fixed T (hostZ z enc mat Γ H E ω.2 x u)) (h' := fun x v => fixed T (host 0 z ω enc mat Γ H E x v))
    (Inv := fun u v => Near₀ u v ∧ Sound T z (nth ω.2) No enc v.1 v.2) (Bad := fun u => Clash u.2.2) (fun x u hu => fixed_leaves T _ ?_)
    (fun x u v ⟨hn, S⟩ hc => ?_) (𝒜 z.public) (s := .start) (t := (.empty, [])) (.inr ⟨⟨rfl, rfl, List.Subset.refl _⟩, sound_empty T z _ _ enc⟩)
  · have := c (fun y => Common.ind (RealWins H E NG N y ∧ ¬ Clash y.2.2.2)) (fun y => Common.ind (Wins H E NG N y.1 y.2))
      (fun _ => ind_le_one _) fun r r' h => by
        rcases h with h | ⟨e, ⟨e₁, -, e₂⟩, -⟩
        · rw [ind_neg fun w => w.2 h]; exact zero_le
        · exact ind_mono fun w => ⟨fun a => w.2 (clash_sub a e₂), by rw [← e, e₁]; exact w.1⟩
    simpa only [one_mul, add_zero] using this
  · rcases x with x | mv
    · cases x <;> first | exact hu | (simp only [hostZ, hostOpen]; rw [onT_map]; exact Late.leaves_seq (leaves_all _ fun _ => trivial) fun _ _ => hu)
    · have w {γ : Type} (c : Code p π γ) (s : Book p.N π × Log p π) (hs : Clash s.2) : Leaves (fun y => Clash y.2.2)
          (onT T (c.serve (hand z (fun x => spread' z (nth ω.2) (.inl x)) fun n _ _ _ => pure (nth ω.2 n)) s)) := by
        rw [hand_walk .empty, walk_log]
        exact Late.leaves_seq (leaves_all _ fun _ => trivial) fun _ _ => clash_sub hs (List.subset_append_right _ _)
      simp only [hostZ, hostOpen]
      rcases deal_cases mv u.1 with ⟨n, M, a, o, c, x, rfl, hr, hx⟩ | hd
      · rw [moveG_deal _ _ _ _ _ _ _ _ _ hr hx, onT_bind]
        refine Late.leaves_seq (w _ _ hu) fun r hc => ?_
        rcases r with ⟨_ | sid, t⟩
        · exact hc
        · simp only [Option.elim]
          rw [onT_bind]
          refine Late.leaves_seq (leaves_all _ fun _ => trivial) fun k _ => ?_
          rw [onT_map]; exact Late.leaves_seq (w _ _ hc) fun _ h => h
      · rw [moveG_other _ _ _ _ _ _ _ _ _ hd, onT_map]; exact Late.leaves_seq (w _ _ hu) fun _ h => h
  · have hv : ¬ Clash v.2 := fun a => hc (clash_sub a hn.2.2)
    refine (coupled_right (R := fun r r' => Clash r.2.2.2 ∨ r.1 = r'.1 ∧ Near₀ r.2 r'.2) ?_
      fun r hr => (fixed_leaves T _ (kept p π 0 z ω enc mat Γ H E T x v he hω) r hr).2 S).mono ?_ le_rfl le_rfl
    · rw [fixed_onT, fixed_onT]
      rcases x with x | mv
      · cases e : isNonce (.inr x)
        · have a : hostZ z enc mat Γ H E ω.2 (.inl x) u = (·, u) <$> spread' z (nth ω.2) (.inl x) := by cases x <;> first | rfl | cases e
          have b : host 0 z ω enc mat Γ H E (.inl x) v = (·, v) <$> look z 0 ((0 : Stage) = 0) No v.1 x := by cases x <;> first | rfl | cases e
          rw [a, b, look_zero _ rfl 0 (nth ω.2) v.1 e, onT_map, onT_map]
          exact cp_maps _ fun _ => .inr ⟨rfl, hn⟩
        · cases x <;> first | (cases e; done) | exact Cp.pure (.inr ⟨rfl, hn⟩)
      · simp only [host, if_neg hv]
        rw [onT_map, ← bind_pure (onT T (hostZ ..))]
        refine (move_zero T z enc ω mat Γ H E hω mv u v hn S).bind fun r r' h => .pure ?_
        rcases h with h | ⟨e, h⟩
        · exact .inl h
        · dsimp only
          split
          · exact .inl (clash_sub ‹_› h.2.2)
          · exact .inr ⟨e, h⟩
    · rintro r r' ⟨h | ⟨e, h⟩, h' | h'⟩
      exacts [.inl h, .inl h, .inl (clash_sub h' h.2.2), .inr ⟨e, h, h'⟩]
theorem card_digest' : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 512 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem twins_le (n : ℕ) : mean (unif (Fin n → Digest)) (fun ν => Common.ind (¬ Injective ν)) ≤ (n : ℝ≥0∞) ^ 2 / 2 ^ 512 := by
  have one (i j : Fin n) : mean (unif (Fin n → Digest)) (fun ν => Common.ind (i ≠ j ∧ ν i = ν j)) ≤ (2 ^ 512)⁻¹ := by
    refine Eq.trans_le (by convert Late.Chain.resample (V := fun _ : Fin n => Digest) i _) ?_
    rw [mean_comm]
    refine mean_le _ fun g _ => ?_
    by_cases e : i = j
    · simp [e, ind_neg]
    · refine le_trans (mean_mono _ fun v _ => ind_mono (p' := v = g j) fun h => by simpa [update_apply, Ne.symm e] using h.2) ?_
      rw [← card_digest', mean_ind_eq]; simp [unif]
  calc _ ≤ mean (unif (Fin n → Digest)) fun ν => Common.ind (∃ a ∈ (univ : Finset (Fin n × Fin n)), a.1 ≠ a.2 ∧ ν a.1 = ν a.2) :=
        mean_ind_mono _ fun ν _ h => let ⟨i, j, e, ne⟩ := not_injective_iff.1 h; ⟨(i, j), mem_univ _, ne, e⟩
    _ ≤ ∑ _a : Fin n × Fin n, (2 ^ 512 : ℝ≥0∞)⁻¹ := (mean_ind_exists_le _ _ _).trans (sum_le_sum fun a _ => one a.1 a.2)
    _ = _ := by simp [sq, div_eq_mul_inv]
theorem splits : Splits := by
  intro p π enc mat Γ _ H E 𝒜 NG N a _ _ _ he ha e h₀ rule
  rw [unfolds, wins]
  have fin : (mean (Env.closed.law (seeds (n := p.N) π)) fun z => mean (unif (Late.Draws (kinds p π))) fun ω =>
      Common.ind (Injective ω.2) * winsAt 0 z ω enc mat Γ H E NG N 𝒜) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le _ fun z _ => mean_le _ fun ω _ => mul_le_one' (ind_le_one _) (mean_le _ fun _ _ => ind_le_one _))
  have key (z : Seeds p.N π) : realAt z enc mat Γ H E 𝒜 (fun y => Common.ind (RealWins H E NG N y)) ≤ (mean (unif (Late.Draws (kinds p π))) fun ω =>
      Common.ind (Injective ω.2) * winsAt 0 z ω enc mat Γ H E NG N 𝒜) + .ofReal e + (p.procs : ℝ≥0∞) ^ 2 / 2 ^ 512 := by
    have s : realAt z enc mat Γ H E 𝒜 (fun y => Common.ind (RealWins H E NG N y)) ≤
        realAt z enc mat Γ H E 𝒜 (fun y => Common.ind (RealWins H E NG N y ∧ ¬ Clash y.2.2.2)) + realAt z enc mat Γ H E 𝒜 fun y => Common.ind (Clash y.2.2.2) := by
      unfold realAt; rw [← mean_add]
      exact mean_mono _ fun y _ => (ind_mono fun w => (Classical.em (Clash y.2.2.2)).symm.imp_left (⟨w, ·⟩)).trans (ind_or_le _ _)
    refine s.trans ?_
    rw [add_right_comm]
    refine add_le_add ?_ (collides p π z enc mat Γ H E 𝒜 a e h₀ (ha _) (rule _))
    rw [realAt, real_split, mean_unif_prod, mean_comm]
    refine le_trans (mean_mono _ fun ν _ => ?_) ((mean_add _ _ _).trans_le (add_le_add le_rfl (twins_le p.procs)))
    by_cases hν : Injective ν
    · refine le_trans ?_ le_self_add
      rw [← mean_const (unif (Engine.Coins p)) (mean _ _)]
      refine mean_mono _ fun c _ => ?_
      rw [ind_pos hν, one_mul]
      exact Late.averaged' law₂ _ _ _ _ fun T => zero_le_game T z enc (c, ν) mat Γ H E he hν 𝒜 NG N
    · exact ((mean_le _ fun _ _ => ind_le_one _).trans (ind_pos hν).ge).trans le_add_self
  have all := mean_mono (Env.closed.law (seeds (n := p.N) π)) fun z _ => key z
  rw [mean_add, mean_add, mean_const, mean_const] at all
  refine (ENNReal.toReal_mono (by finiteness) all).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h₀]
  simp
end Gyre.Keyed.Typed.Lifted
