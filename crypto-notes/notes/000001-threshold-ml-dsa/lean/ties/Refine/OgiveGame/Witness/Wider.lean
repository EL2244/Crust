import Refine.OgiveGame.Witness.Pairs
/-! # A win beside an answered List -/
noncomputable section
namespace Refine.Ogive.Play.Lives
open Classical Function
open Common hiding part fixed
open _root_.Ogive (Hash)
open _root_.Ogive.Three (State Checked vector)
open Rime.Live.Sign (mem_unif)
open Rime.Live (fine)
open Three
set_option maxRecDepth 4000

def Reach {Q σ : Type} {R : Q → Type} (host : (y : Q) → σ → PMF (R y × σ)) : List Q → σ → σ → Prop
  | [], s, t => s = t
  | y :: l, s, t => ∃ r ∈ (host y s).support, Reach host l r.2 t
def script {Q α : Type} {R : Q → Type} (o : α) : List Q → Prog Q R α | [] => .ret o | y :: l => .ask y fun _ => script o l
theorem reach_mem {Q σ α : Type} {R : Q → Type} (host : (y : Q) → σ → PMF (R y × σ)) (o : α) :
    ∀ l s t, Reach host l s t → (o, t) ∈ (lawWith host (script o l) s).support
  | [], _, _, h => h ▸ pure_mem _
  | _ :: l, _, t, ⟨r, m, h⟩ => bind_mem m (reach_mem host o l r.2 t h)
attribute [local irreducible] w1Encode Common.sampleInBall fine take useHint PK.encode in
theorem verifies {f} {Y : Play.Setup f} (h : Y.Fit) (k : PK) (M) :
    Common.fixed (calm h) (accepts _root_.Ogive.fips 55 k M ⟨take 48 fine, 0, fun _ => false⟩) = .pure True := by
  have e (y) : Hop.eval (calm h) (_root_.Ogive.fips y) = fine := rfl
  rw [Hop.fixed_eval _ (by unfold accepts verify recompute digest _root_.Ogive.fips; exact fun _ _ _ _ => trivial)]
  simp only [accepts, verify, recompute, digest, Hop.eval_bind, Hop.eval_pure, e]
  simp [Common.size, centred, weight]
theorem step {Y : Three.Setup} (K : Calls Y) {g a x s i r y k l t} (hi : i ≠ Y.u) (e : @Request.run (shake g) (K.φ g) (s.keepers i) r = (some y, k))
    (rest : Reach (host K g a x) l { s with keepers := update s.keepers i k, log := (r.answered (some y, k)).map (i, ·) ++ s.log } t) :
    Reach (host K g a x) (.inr (.send i r) :: l) s t := ⟨_, pure_mem _, by simp only [if_neg hi, e]; exact rest⟩

/-- A run in which one honest party approves and answers a List on a message. -/
theorem one_reply (Y : Three.Setup) (K : Calls Y) (h : Y.Fit) (hQ : 16 ≤ Y.Qa) : ∃ l t, ∃ S : Ogive.Three.Seats Y.Γ, ∃ q x,
    _root_.Ogive.Seated .three S ∧ S q ≠ Y.u ∧ Reach (host K (calm h) (0, 0) (some 0)) l ⟨.start, keepers (0, 0) 0 0, []⟩ t ∧ t.σ.key = some 0 ∧
    t.log = [(S q, x)] ∧ x.own ∧ x.set = seats S := by
  have f := h.1.2
  simp only [Setup.τ, formOf, if_true] at f
  have hN : 3 ≤ Y.N := by have c : ∀ ρ ∈ rows, ρ.n ≠ 0 → 3 ≤ ρ.n := by decide
                          exact f.2.1 ▸ c _ h.row f.1
  let S : Ogive.Three.Seats Y.Γ := Fin.castLE hN
  have hS : _root_.Ogive.Seated .three S := Fin.strictMono_castLE hN
  obtain ⟨q, hq⟩ : ∃ q, S q ≠ Y.u := by
    by_contra c; push Not at c
    exact absurd (seated_injective hS ((c 0).trans (c 1).symm)) (by decide)
  let g := calm h; let a : Rho × Mat := (0, 0); let named : Ogive.Three.Named Y.Γ := ⟨0, 0⟩
  have ex : S q ≠ Y.Γ.u ∧ ∃ p, S p = S q := ⟨hq, q, rfl⟩
  have pq : ex.2.choose = q := seated_injective hS ex.2.choose_spec
  let k := keepers a (vector a.2 (0 : Y.Party → Pair)) 0 (S q); let φ := K.φ g 0
  let P := pooled (Y := Y) 0 0 S q 16 [k.s.link φ (S (q + 1) + 1) (bits (0 : Hash)), k.s.link φ (S (q + 2) + 1) (bits (0 : Hash))]
    [k.s.triple (seats S) (S (q + 2) + 1), k.s.triple (seats S) (S (q + 1) + 1)] (k.s.common φ (bits (0 : Hash)) (seats S)) (upTo 16 (kit g 0 S named q))
  have kp : (k.keep P).1 = ⟨k.s, [P], [], [], [], [P.id]⟩ := by
    rw [Keeper.keep, if_pos ⟨rfl, rfl, List.not_mem_nil, show 0 < 16 by decide, show 0 < 2 ^ 16 by decide⟩]; rfl
  obtain ⟨x₁, b₂, b₃, r₀, r₁, r₃, K₁, K₂, K₃, P', d1, mu, y, e₀, e₁, e₂, e₃, ld, pp, pc, pk, -⟩ :=
    to_list (K.reads g 0 (calm_drawn h)) 0 _ (s := k.s) (a := P) (p := q) [P.id] hS ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, show 1 ≤ 16 by decide, rfl⟩
      ⟨List.cons_ne_nil _ _, fun G m => by
        rcases List.mem_pair.1 m with rfl | rfl <;> exact let ⟨key, e⟩ := link_eq h ⟨rfl, rfl⟩ _ 0; ⟨key, _, e⟩⟩ (k := 0) rfl
  letI := shake g
  obtain ⟨z, rz, sz⟩ : ∃ z, readList b₃ = .ok z ∧ z.set = seats S := by
    rcases e : readList b₃ with _ | z
    · simp only [Keeper.list, e] at e₃; cases (congrArg Prod.snd e₃)
    · refine ⟨z, rfl, ?_⟩
      by_contra c
      simp only [Keeper.list, e, need, bind, Except.bind, c, false_and, and_false, if_false] at e₃; cases (congrArg Prod.snd e₃)
  have sz' : Ogive.Three.Sized S 16 16 := ⟨hS, by decide⟩
  refine ⟨([Three.Move.deal 0, .pool S 16 16, .toss 0 named, .keep (S q) 0] ++ [Request.commit (head P), .open (head P ++ x₁), .take b₂,
    .list b₃ Y.did Y.gid (S q + 1) (seats S) [] []].map (Three.Move.send (S q))).map .inr, ?_, S, q, ⟨true, d1, z.set, Rime.format z.ctx z.msg⟩, hS, hq, ?_, ?_, ?_, rfl, sz⟩
  rotate_left
  · refine ⟨_, deal₃ K h g a, _, map_mem _ (by
      simp only [Ogive.Three.answer, dealt₃, Option.isSome_some, sz', and_self, if_true]
      exact bind_mem (mem_unif 0) (pure_mem _)), _, map_mem _ (by
      simp only [Ogive.Three.answer, State.start, update_self, Option.orElse_eq_orElse, Option.orElse_none, Option.filter,
        Option.isNone_none, Nat.zero_add, show (16 ≤ Y.Γ.Qa) from hQ, and_self, decide_true, if_true, Option.elim_some]
      exact bind_mem (mem_unif 0) (pure_mem _)), _, pure_mem _, ?_⟩
    simp only [keeping, update_self, dif_pos ex, pq, Option.elim_some]
    refine step K hq (k := K₁) (by simp only [update_self]; erw [kp]; simp only [Request.run]; erw [e₀]; simp [said]; rfl) ?_
    refine step K hq (k := K₂) (by simp only [update_self]; exact congrArg said e₁) ?_
    refine step K hq (k := K₃) (by simp only [update_self]; exact congrArg done e₂) ?_
    refine step K hq (by simp only [update_self]; exact congrArg said e₃) ?_
    exact rfl
  · rfl
  · simp only [Request.answered, logged, rz, dealt₃]; rfl

theorem wider : Three.Wider := fun Y K h hQ => by
  obtain ⟨l, t, S, q, x, hS, hq, reach, key, log, own, set⟩ := one_reply Y K h hQ
  let o : Ogive.Forgery := (x.msg, ⟨take 48 fine, 0, fun _ => false⟩)
  have m := reach_mem _ o l _ _ reach
  have op : Goal.New t.log x.msg .opened := by
    rw [log]
    rintro ⟨e, he, -, all⟩
    obtain rfl := List.mem_singleton.1 he
    have one (p) (hp : S p ≠ Y.u) : p = q := by
      obtain ⟨_, c⟩ := all (S p) hp (by rw [set]; exact (has_seats_party h _ _).2 ⟨p, rfl⟩)
      exact seated_injective hS (Prod.mk.inj (List.mem_singleton.1 c)).1
    have fin : ∀ c : Fin 3, c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 1 ≠ c + 2 := by decide
    have a : S (q + 1) = Y.u := by by_contra c; exact absurd (one _ c) (fin q).1
    have b : S (q + 2) = Y.u := by by_contra c; exact absurd (one _ c) (fin q).2.1
    exact absurd (seated_injective hS (a.trans b.symm)) (fin q).2.2
  refine ⟨calm h, fun _ => script o l, calm_drawn h, pos_iff_ne_zero.2 ?_, _, m, ⟨_, by rw [log]; exact .head _, rfl⟩,
    ⟨0, key, verifies h _ _, op⟩, fun T c => ?_⟩
  · refine bind_mem (mem_unif (0, 0)) (bind_mem (piece_zero h.row) (bind_mem m ?_))
    exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨0, key, verifies h _ _, op⟩).symm
  · unfold Goal.New at c
    refine absurd c (not_lt.2 (T ▸ (Finset.card_pair hq).symm.le.trans (Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)))
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact .inr ⟨x, by rw [log]; exact .head _, own, rfl⟩
    · exact .inl (Finset.mem_singleton.1 hi)
end Refine.Ogive.Play.Lives
