import Refine.GlazeNamed.Proof.Watched.Base
/-! # The shadow follows the steps of a pool -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {g : Y.Tables} {S : Finset (Party Y.ρ)} {a p p' : Pool} {X : Outer} {φ : Form} {B : Order Y.G} {H : Hash} {i : Party Y.ρ}
  {t : Notes Y} {st : Y.S.State} {id : B32} {h : Glaze.Game.Held Y.G} {r : Round Y.G} {mm : Glaze.Game.Made} {d : Public × Ledger Y.G × Vault Y.G} {f : Flow}
  {m out : Bytes}

theorem same_at {l l' : List Block} (e : l.length = l'.length) (h : ∀ n : ℕ, SameBlock l[n]! l'[n]!) (b : ℕ) {x y} (s : SameBlock x y) (n : ℕ) :
    SameBlock (l.set b x)[n]! (l'.set b y)[n]! := by
  by_cases c : n = b ∧ b < l'.length
  · obtain ⟨rfl, c⟩ := c
    rw [getElem!_pos _ _ (by simp [e, c]), getElem!_pos _ _ (by simp [c])]; simpa using s
  · have (k : List Block) (z) (hl : k.length = l'.length) : (k.set b z)[n]! = k[n]! := by
      by_cases d : n = b
      · rw [List.set_eq_of_length_le (by omega)]
      · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
    rw [this _ _ e, this _ _ rfl]; exact h n
theorem Shadows.put (h : Shadows a p) (b : ℕ) {x y} (e : SameBlock x y) : Shadows (a.put b x) (p.put b y) :=
  { h with state := ⟨by simp [Pool.put, h.state.1], same_at h.state.1 h.state.2 b e⟩ }
/-- A block that is neither bound nor proved asks nothing of the shadow. -/
theorem Shadows.drop (h : Shadows a p) (b : ℕ) {y} (e : ∀ x, SameBlock x y) : Shadows a (p.put b y) :=
  { h with state := ⟨by simp [Pool.put, h.state.1], fun n => by
      by_cases c : b < a.state.length
      · have := same_at h.state.1 h.state.2 b (e a.state[b]) n
        rwa [List.set_getElem_self] at this
      · have := same_at h.state.1 h.state.2 b (e .used) n
        rwa [List.set_eq_of_length_le (by omega)] at this⟩ }
theorem any_used (x : Block) : SameBlock x .used := by cases x <;> trivial
theorem Shadows.wipe (h : Shadows a p) (Γ b) : Shadows a (p.wipe Γ b) := { h with }
theorem drop_strs {n} (f : Party Y.ρ → Fin n → Fin 256) {j} (hj : j ∈ S) (r : Bytes) :
    cut n (((across (G := Y.G) S fun j => str (f j)).flatten ++ r).drop (n * (across (G := Y.G) S (·.val)).idxOf j.val)) = f j := by
  have c := at_idx hj
  generalize (across (G := Y.G) S (·.val)).idxOf j.val = k at c
  unfold At at c
  rw [across_eq]
  generalize members (G := Y.G) S = L at c
  induction L generalizing k with
  | nil => cases c
  | cons x L ih =>
    cases k with
    | zero => cases c; simpa [List.append_assoc] using cut_app (f j) _
    | succ k =>
      rw [List.map_cons, List.flatten_cons, List.append_assoc, show n * (k + 1) = (str (f x)).length + n * k by simp; ring, ← List.drop_drop,
        List.drop_left]
      exact ih k c

theorem block_of {x s b s'} (h1 : Parse.take 32 m = some (x, s)) (h2 : Parse.num 2 s = some (b, s')) : blockIn m = b ∧ b < 2 ^ 16 := by
  obtain ⟨-, -, rfl⟩ := Parse.take_some.1 h1
  exact ⟨(Parse.num_some.1 h2).2.1, Parse.num_lt h2⟩

theorem seen_echo (k) (sh : Shadows a p) (w : p.echo m = .ok (out, p')) : ∃ a', Yields g (watched k S B a (.echo m)) a' ∧ Shadows a' p' := by
  unfold Pool.echo at w
  split at w
  swap; · cases w
  simp only [ex_bind, ex_pure, Prod.mk.injEq] at w
  obtain ⟨all, h1, _, -, -, rfl⟩ := w
  obtain ⟨n, wl, rfl⟩ := Parse.lists_of h1
  have part (j : ℕ) (hj : j < 3) : ((List.range a.set.length).map fun l => (all.flatten.drop (64 * (3 * l + j))).take 64) =
      (List.range p.set.length).map fun l => all[3 * l + j]! := by
    rw [sh.named.2.1]
    refine List.map_congr_left fun l hl => ?_
    have := List.mem_range.1 hl
    rw [Honest.chunk all _ wl (by omega), getElem!_pos all _ (by omega)]
  exact ⟨_, rfl, { sh with lines := fun _ => ⟨part 0 (by omega), part 1 (by omega)⟩, link := nofun }⟩

theorem seen_toss (R : ReadsAll X g φ (unsized B)) (L : Live g H i S B t st id h r mm p) (sh : Shadows a p)
    (w : (p.tossed (programsFor X d i S (unsized B) f) (Y.numbers X d.1 (unsized B)) m).run = some (.ok (out, p'))) :
    ∃ a', Yields g (watched d.1 S (unsized B) a (.toss m)) a' ∧ Shadows a' p' := by
  have aid : cut 32 a.id = id := by rw [sh.named.1, L.named.1, cut_str]
  have aset := sh.named.2.1.trans L.named.2.1
  obtain ⟨hl, x, tt, ⟨⟨n, wl, rfl⟩, -⟩, ⟨hlam, hseed⟩, tl, -, rfl⟩ := tossed_told w
  obtain ⟨u, rfl⟩ := exists_strs (G := Y.G) (S := S) (n.trans L.card) wl
  obtain ⟨l1, l2, l3⟩ := L.lines (by simp [hl])
  let zs : Ora₂ Y.G := .toss (trAt g d.1) B.sn id (onSet S fun l => ((r.lines l).1, (r.lines l).2.1, u l))
  have es : str (g (.inl (.inl (.inr (.inl (.inr zs)))))) = tt.seed := by
    have : str (g (.inl (.inl (.inr (.inl (.inr zs)))))) = _ := R.gives (.inl (.inr (.inl (.inr zs))))
      (by rw [trAt, Common.take, List.length_take, List.length_ofFn]; rfl) rfl
    rw [this, hseed, prog_digest _ _ _ _ _ _ (by decide), trAt_eq R, L.named.1, given_onSet, List.flatMap_def, List.flatMap_def,
      across_map, L.card, range_across (G := Y.G) (S := S) fun l j a => by rw [L.named.2.1, l1, l2, a.get, a.get, a.get, a.get]]
    rfl
  have el : four (g (.inl (.inl (.inr (.inl (.inr (.link (g (.inl (.inl (.inr (.inl (.inr zs))))))))))))) = tt.lambda := by
    have : linkChallenge _ _ = _ := R.gives (.inl (.inr (.inl (.inr (.link (g (.inl (.inl (.inr (.inl (.inr zs)))))))))))
    unfold linkChallenge stream at hlam this
    rw [prog_H _ _ _ _ _ _ (by decide), ← es, this] at hlam
    exact Option.some.inj hlam
  have eo : (onSet (Γ := Y.G) S fun j => (cut 64 (placeIn a a.roots j), cut 64 (placeIn a a.tossCommits j),
      cut 32 ((across (G := Y.G) S fun j => str (u j)).flatten.drop (32 * a.set.idxOf j.val)))) =
      onSet S fun l => ((r.lines l).1, (r.lines l).2.1, u l) := funext fun j => by
    unfold onSet; split
    · rename_i hj
      have := drop_strs u hj []
      rw [List.append_nil] at this
      beta_reduce
      rw [(sh.lines hl).1, (sh.lines hl).2, l1, l2, placeIn_across aset hj, placeIn_across aset hj, cut_str, cut_str, aset, this]
    · rfl
  refine ⟨{ a with toss := some ⟨tt.seed, tt.lambda, []⟩ }, ?_,
    { sh with lines := nofun, link := by rintro _ ⟨⟩; exact ⟨_, rfl, rfl, rfl⟩, toss := fun x hx => ?_ }⟩
  · rw [watched, aid, ← es, ← el]
    exact (Yields.look _).bind (by rw [eo]; exact (Yields.look _).bind ((Yields.look _).bind rfl))
  · have := L.tag.2.1.1 (by rw [show p.toss = some x from hx]; rfl)
    rw [hl] at this; cases this

theorem seen_reveal {M} (R : ReadsAll X g φ (unsized B)) (L : Live g H i S B t st id h r mm p) (card : S.card = (Y.Δ.row B.row).T') (sh : Shadows a p)
    (w : p.reveal (programsFor X d i S (unsized B) f) (Y.numbers X d.1 (unsized B)) m M = .ok (out, p')) :
    ∃ a', Yields g (watched d.1 S (unsized B) a (.reveal m M)) a' ∧ Shadows a' p' := by
  have aid : cut 32 a.id = id := by rw [sh.named.1, L.named.1, cut_str]
  have aset := sh.named.2.1.trans L.named.2.1
  obtain ⟨b, cms, sums, tt, drawn, cm, pu, l3, -, -, ht, -, -, rfl⟩ := reveal_ok w
  have em := reveal_request pu
  have pu' := Parse.all_ok.1 pu
  simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at pu'
  obtain ⟨_, _, b1, _, _, b2, _, _, -, _, _, b4, _, _, b5, ⟨-, eb', -, ec, es⟩, -⟩ := pu'
  obtain ⟨eb, bl⟩ := block_of b1 b2
  rw [eb'] at eb bl
  rw [ec] at b4
  rw [es] at b5
  clear pu w ec es
  have l4 := (Parse.many_shape b4).2.1
  obtain ⟨u, rfl⟩ := exists_strs (G := Y.G) (S := S) (l3.trans L.card) l4
  obtain ⟨v, rfl⟩ := exists_padded (G := Y.G) (unsized B) (b := _) (Parse.take_le b5).1
  have rest : m.drop (38 + M.length) = (across (G := Y.G) S fun j => str (u j)).flatten ++ padded (unsized B) v := by
    rw [em, List.append_assoc, List.drop_left' (by simp only [List.length_append, L.named.1, str_length, two, le_length])]
  have sums : (m.drop (38 + M.length)).drop (64 * a.set.length) = padded (unsized B) v := by
    rw [rest, sh.named.2.1, ← l3, Nat.mul_comm, ← Honest.flatten_length _ l4, List.drop_left]
  have cm (j) (hj : j ∈ S) : cut 64 ((m.drop (38 + M.length)).drop (64 * a.set.idxOf j.val)) = u j := by rw [rest, aset, drop_strs u hj]
  have tg := L.tag.1
  rw [ht] at tg
  obtain ⟨tag, -, tg⟩ := Option.map_eq_some_iff.1 tg
  have sd : cut 64 (a.toss.elim [] (·.seed)) = tag := by
    obtain ⟨t', e, w, -⟩ := sh.toss tt ht
    rw [show a.toss = some t' from e, Option.elim_some, w]; exact (congrArg _ tg.symm).trans (cut_str _)
  obtain ⟨v', e1, e2⟩ : ∃ v', (anyOf (padded (unsized B) · = padded (unsized B) v)).getD 0 = v' ∧ padded (unsized B) v' = padded (unsized B) v := by
    rcases e : anyOf (padded (unsized B) · = padded (unsized B) v) with _ | v'
    exacts [(anyOf_none e v rfl).elim, ⟨v', rfl, anyOf_some (P := (padded (unsized B) · = padded (unsized B) v)) e⟩]
  have mu : Common.take 64 (hashed g (trAt g d.1 ++ ([0, 0] ++ M))) = read (X.shake ((Y.numbers X d.1 (unsized B)).tr ++ [0, 0] ++ M)) 0 64 := by
    rw [shake_take R, trAt_eq R, List.append_assoc]
  rw [← eb]
  refine ⟨_, (Yields.bind (p := Common.digest hashedAt _ _) (a := Common.take 64 (hashed g (trAt g d.1 ++ ([0, 0] ++ M))))
    ((Yields.look _).bind ((Yields.look _).bind rfl)) ((Yields.look _).bind rfl)), sh.put _ ?_⟩
  rw [SameBlock, SameBound]
  dsimp only
  refine ⟨?_, by rw [mu]; rfl, sums, rfl⟩
  rw [aid, sd, sums, e1, show onSet (Γ := Y.G) S (fun j => cut 64 ((m.drop (38 + M.length)).drop (64 * a.set.idxOf j.val))) = onSet S u from
    funext fun j => by unfold onSet; split <;> [exact congrArg some (cm j ‹_›); rfl], mu]
  refine Eq.trans (R.gives (.inl (.inr (.inl (.inl (.content ..))))) (by rw [eb]; exact bl) (by rw [given_onSet, across_length]; exact card) (by simp [Mldsa.read])
    (read_read _ _).symm) ?_
  rw [prog_digest _ _ _ _ _ _ (by decide), given_onSet, across_map, across_map, padded_read, e2, L.named.1, tg, L.named.2.1, across_map]
  rfl

attribute [local irreducible] Yields
theorem yields_steer (R : Rules) (k : Public) (mu : Bytes) (w : Pad 11) : Yields g (do
    let y ← Common.each 64 fun n => hashedAt (mu ++ Common.w1Encode (R.high k w n))
    (fun c => (R.pick k w c).map c) <$> JointTest.challenges (fun ct => hashedAt (.ofFn ct)) y) (picked g R k mu w) := by
  let y (j : Fin 64) : Out := hashed g (mu ++ Common.w1Encode (R.high k w j))
  refine Yields.next y (Yields.each y fun j => Yields.look _) (Yields.over (fun j => Common.sampleInBall (hashed g (.ofFn (JointTest.seedOf (y j))))) ?_ ?_)
  · rw [JointTest.challenges]
    exact Yields.each _ fun j => Yields.over _ (Yields.look _) rfl
  · simp only [picked, y]

theorem seen_score {κ seed} (R : ReadsAll X g φ (unsized B)) (L : Live g H i S B t st id h r mm p) (big : B.size < 2 ^ 16) (sh : Shadows a p)
    (run : (p.score (programsFor X d i S (unsized B) f) (Y.numbers X d.1 (unsized B)) κ m seed).run = some (.ok (out, p'))) :
    ∃ a', Yields g (watched d.1 S (unsized B) a (.score m)) a' ∧ Shadows a' p' := by
  have ia : cut 32 a.id = id := by rw [sh.named.1, L.named.1, cut_str]
  unfold Pool.score at run
  simp only [History.run_bind, History.run_except', Option.some.injEq] at run
  obtain ⟨⟨id', b, seeds⟩, e1, _, en, run⟩ := run
  obtain ⟨rfl, hb⟩ := History.need_ok.1 en
  have em := score_request e1
  have pu := Parse.all_ok.1 e1
  simp only [Parse.bind_some, Parse.pure_some, Prod.mk.injEq] at pu
  obtain ⟨_, _, b1, _, _, b2, _, _, b3, ⟨-, eb', es⟩, -⟩ := pu
  obtain ⟨eb, small⟩ := block_of b1 b2
  rw [eb'] at eb small
  rw [es] at b3
  clear es e1 en
  dsimp only at hb
  obtain ⟨sd, rfl⟩ := exists_strs (G := Y.G) (S := S) ((Parse.many_shape b3).1.trans L.card) (Parse.many_shape b3).2.1
  have cs (j) (hj : j ∈ S) : cut 32 (m.drop (34 + 32 * a.set.idxOf j.val)) = sd j := by
    have := drop_strs sd hj []
    rw [List.append_nil] at this
    rw [← List.drop_drop, em, List.drop_left' (by simp only [List.length_append, L.named.1, str_length, two, le_length]), sh.named.2.1,
      L.named.2.1, this]
  rw [watched, eb]
  have sb := sh.state.2 b
  have st := L.stages _ hb
  revert st; revert run; revert sb
  rcases a.state[b]! with _ | _ | ⟨dr, u⟩ | _ | _ <;> rcases hs : p.state[b]! with _ | _ | ⟨drawn, bd⟩ | _ | _ <;> intro sb run st <;>
    first | exact sb.elim | exact (History.run_throw run).elim | skip
  simp only [History.run_bind, History.run_except', Option.some.injEq, History.run_pure, History.orElse_ok, History.need_ok] at run
  obtain ⟨_, h0, _, -, cells, h5, ⟨scores, j⟩, -, w⟩ := run
  cases w
  obtain ⟨w₀, hw₀⟩ : ∃ w, bd.sums = padded (unsized B) w := by
    revert st
    cases h.stage b <;> intro st <;> first | exact st.elim | exact ⟨_, st.2.2.2.2.2.2.1⟩ | exact (st.2.2.1 h0).elim
  obtain ⟨w, hw⟩ : ∃ w, anyOf (padded (unsized B) · = u.sums) = some w := by
    rw [anyOf, dif_pos ⟨w₀, by rw [sb.2.2.1, hw₀]⟩]; exact ⟨_, rfl⟩
  have oe := opened_eq (i := i) (S := S) R (by
    have : B.blocks * B.K < 2 ^ 16 := big
    have := L.named.2.2.2
    show B.K < _; nlinarith) d f d.1 (id := id) small ((unsized B).read w) (read_read _ _).symm sd
  rw [← L.named.1, ← L.named.2.1, padded_read, anyOf_some hw, sb.2.2.1] at oe
  cases h5.symm.trans oe
  let W (n : Fin (unsized B).K) : Pad 11 := (unsized B).read w n - ∑ l ∈ S, JointTest.trim (unsized B).rules.ten
    (if l ∈ S then g (.inl (.inl (.inr (.inl (.inl (.cellPad id l b (sd l) n)))))) else 0)
  refine ⟨_, Yields.next (fun n => picked g (unsized B).rules d.1 u.mu (W n)) (Yields.each _ fun n => ?_) (Yields.pure _), sh.put _ (x := .bound [] _) ?_⟩
  · refine Yields.next _ (Yields.members (fun l => g (.inl (.inl (.inr (.inl (.inl (.cellPad id l b (sd l) n))))))) fun l hl => ?_) ?_
    · rw [ia, cs l hl]; exact Yields.look _
    · simp only [hw, Option.getD_some]
      exact yields_steer _ d.1 u.mu (W n)
  refine ⟨sb.1, sb.2.1, sb.2.2.1, ?_⟩
  have mu : u.mu = bd.mu := sb.2.1
  simp only [List.map_ofFn, mu]
  refine congrArg List.ofFn (funext fun n => ?_)
  simp only [Function.comp, Option.map_map]
  rw [show (programsFor X d i S (unsized B) f).steer bd.mu _ _ = X.steer d.1 bd.mu _ from rfl, R.steers]
  rfl

theorem called_same (h : Shadows a p) {Γ Γ' : Setting} (e : Γ'.perBlock = Γ.perBlock) {b k sent dr bd} (c : p.called Γ m = .ok (b, k, sent, dr, bd)) :
    ∃ d bd', a.called Γ' m = .ok (b, k, sent, d, bd') ∧ SameBound bd' bd := by
  obtain ⟨c1, -, c2, c3, c4, c5⟩ := called_ok c
  have s := h.state.2 b
  rw [c4] at s
  have kb {α β : Type} (x : α) (f : α → Except Abort β) : (Except.ok x >>= f) = f x := rfl
  unfold Pool.called
  rw [h.named.2.1, e, c1]
  simp only [kb, h.names]
  simp only [kb, Pool.names, Honest.need_true (⟨trivial, c2⟩ : _ ∧ _), Honest.need_true c3]
  revert s
  rcases a.state[b]! with _ | _ | ⟨d, u⟩ | _ | _ <;> intro s <;> first | exact s.elim | skip
  simp only [Honest.need_true ((SameBound.nil s).not.2 c5), kb]
  exact ⟨_, _, rfl, s⟩

end Refine.Glaze.Play
