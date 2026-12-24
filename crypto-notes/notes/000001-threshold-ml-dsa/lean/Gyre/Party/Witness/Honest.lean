import Gyre.Party.Witness.HonestToy
import Gyre.Party.Proof.HonestMain
import Gyre.Circuit.Witness.Tapes
/-! # Witnesses: an honest key generation stores a key, and an honest batch signs -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical Polynomial
open Gyre.Circuit (keyPrepare keyFinish)
variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop} (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)

theorem batch_form {O x b B} (hO : Sound O) (h : batchOf O x b = some B) :
    B.sid.length = 64 ∧ B.f = x.who.f ∧ B.len = x.rows B.listed.length + 16 := by
  simp only [batchOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l, -, o, -, h⟩ := h
  split_ifs at h
  cases h
  exact ⟨hO.long.1 .., rfl, rfl⟩
theorem lead_batch {O x book hs c} (e : lead O x book hs = some c) : ∃ b, batchOf O x b = some c.batch := by
  simp only [lead, Option.bind_eq_bind] at e
  split_ifs at e
  · obtain ⟨B, h, e⟩ := Option.bind_eq_some_iff.1 e
    obtain rfl := Option.some.inj e
    exact ⟨_, h⟩
  · simp at e
theorem start_batch {O x me link fresh held here c xs} (hO : Sound O) (h : start O x me link fresh held here = some (c, xs)) :
    c.batch.sid.length = 64 ∧ c.batch.f = x.who.f ∧ c.batch.len = x.rows c.batch.listed.length + 16 := by
  simp only [start, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c', h, l, -, e⟩ := h
  obtain rfl : c' = c := by cases l <;> simp_all
  exact batch_form hO (lead_batch h).choose_spec
theorem mapM_all {β γ : Type} {f : β → Option γ} : ∀ {l : List β} {r : List γ}, l.mapM f = some r → l.map f = r.map some
  | [], r, h => by obtain rfl : [] = r := Option.some.inj h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, t, ht, e⟩ := h
    obtain rfl : b :: t = r := Option.some.inj e
    rw [List.map_cons, hb, mapM_all ht, List.map_cons]
theorem start_member {O x me link fresh held here c xs} (e : start O x me link fresh held here = some (c, xs)) {i} (hi : i ∈ here) :
    ∃ y, join O (me i) x i (link i) (held i) (fresh i) = some y ∧ xs i = y.1 := by
  simp only [start, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, l, hl, e⟩ := e
  have := mapM_all hl
  obtain _ | ⟨a, l⟩ := l
  · cases e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨y, -, ey⟩ := List.mem_map.1 (this ▸ List.mem_map_of_mem hi)
  rw [if_pos hi] at ey
  exact ⟨y, ey.symm, by simp only [if_pos hi, ← ey, Option.getD_some]⟩
theorem start_lead {O x me link fresh held c xs} (e : start O x me link fresh held = some (c, xs)) :
    lead O x ⟨x.who.all.map fun _ => false, x.who.all.map fun _ => false, x.who.all.map fun _ => false, []⟩
      (x.who.all.map fun i => (join O (me i) x i (link i) (held i) (fresh i)).map (·.2)) = some c := by
  simp only [start, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨c', h, l, -, e⟩ := e
  obtain rfl : c' = c := by cases l <;> simp_all
  exact (congrArg _ (List.map_congr_left fun i hi => by rw [if_pos hi])).trans h
theorem not_coin {P : Engine.Plan Fq} {d} (h : Shape P false d) (f) : P ≠ .coin f := by rintro rfl; exact absurd h.1 (by simp)
def keyTask (w : Bool := false) : Task := ⟨.keygen, committee, none, 0, 0, w, none⟩
theorem key_valid (τ) (w : Bool := false) : (keyTask w).Valid (world τ) := ⟨valid τ, by simp [keyTask], by simp [keyTask], by simp [keyTask], by simp [keyTask],
  fun _ => ⟨rfl, rfl⟩, nofun⟩
/-- The key is one of the standard's distribution. -/
def Made (s : Sharing) : Prop := ∃ k : Circuit.KeyDraw, s.rho = k.2.2 ∧ s.t = image (E k.2.2) k.key
attribute [local irreducible] keyPrepare keyFinish in
theorem good_key {o k} (e : (keyPrepare fun _ => Engine.Witness.low).run = (o, some k)) :
    ∃ k' : Circuit.KeyDraw, (keyFinish E k).run.2 = (k'.2.2, image (E k'.2.2) k'.key) := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Circuit.Main.generates
  have hκ := hΨ (Ψ.symm (fun _ => Engine.Witness.low, (0, 0, 0))).1 (Ψ.symm (fun _ => Engine.Witness.low, (0, 0, 0))).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply, e] at hκ
  obtain ⟨_, -, h4⟩ := Option.map_eq_some_iff.1 (Prod.mk.inj hκ).2.symm
  exact ⟨_, h4 ▸ hF E _⟩
/-- The run of the toy world in which four parties generate a key. -/
theorem key_run (hE : ∀ rho, Ends rho) (w : Bool := false) : let O := world fun _ => Engine.Witness.low
    ∃ c xs n s rs, start O (keyTask w) me link fresh (fun _ => none) = some (c, xs) ∧
      let r := drive O H E Ends decoder assemble me n c xs
      (r.1 = .key s [1, 2, 3, 4] rs ∧ Made E s) ∧ ∀ i ∈ [1, 2, 3, 4], ∃ y ∈ (r.2.2 i).stored, y.1.sharing = s ∧ y.1.party = i := by
  intro O
  obtain ⟨c, xs, st, hl, h⟩ := generates (O := O) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := assemble) (keyTask w) me link fresh _ (sound _) keeps rfl (committed _ rfl (key_valid _ w))
  obtain ⟨b1, b2, b3⟩ := start_batch (sound _) st
  replace hl : c.batch.listed = upTo 4 := hl
  have len : c.batch.len = 7260 := b3.trans (by
    show (2944 + 11544) ⌈/⌉ ((if Kind.keygen = .sign then _ else 3) - 1) + 16 = 7260
    simp [Nat.ceilDiv_eq_add_pred_div])
  obtain ⟨n, -, h⟩ := (h (headed _ _ _)).resolve_left (not_zero _ _ _ (.inr (not_coin (shape_keygen E _).1)))
  obtain ⟨o, k, e, -⟩ := Engine.Witness.key_fits
  have e' : (fun t : Fin 11544 => clear O (keyTask w) link fresh c.batch (2944 + t)) = fun _ => Engine.Witness.low :=
    funext fun t => clear_eq _ _ hl b2 b1 (by omega) (by omega)
  rw [e', e] at h
  dsimp only at h
  rw [if_pos (hE _), hl] at h
  obtain ⟨-, s, h1, h2, ⟨P, -, hP⟩, hk⟩ := h
  obtain ⟨k', hk'⟩ := good_key E e
  have good : Made E s := ⟨k', h1.trans (congrArg Prod.fst hk'), h2.trans (congrArg Prod.snd hk')⟩
  obtain ⟨rs, hk⟩ := hk fun i _ => works _ i _ (by decide) _
  refine ⟨c, xs, n, s, rs, st, ⟨hk, good⟩, fun i hi => ?_⟩
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (hP i hi)
  exact ⟨y, hy, by rw [e], by rw [e]⟩
/-- Under oracles of the game that meet all premises, four honest parties generate a key and store their shares. -/
theorem stores (hE : ∀ rho, Ends rho) : ∃ κ g x me link fresh dec, let O := oracles κ g
    Sound O ∧ Keeps dec ∧ (∀ f n l, Points (l.map (·.1)) → Decodes f n l (dec f n l)) ∧ Committed O x me link fresh ∧
    x.who.T = 3 ∧ x.who.f = 1 ∧ ∃ c xs n s rs, start O x me link fresh (fun _ => none) = some (c, xs) ∧
      let r := drive O H E Ends dec assemble me n c xs
      r.1 = .key s [1, 2, 3, 4] rs ∧ ∀ i ∈ [1, 2, 3, 4], ∃ y ∈ (r.2.2 i).stored, y.1.sharing = s ∧ y.1.party = i :=
  ⟨_, _, keyTask, me, link, fresh, decoder, sound _, keeps, decodes, committed _ rfl (key_valid _), rfl, rfl, by
    obtain ⟨c, xs, n, s, rs, st, h, h'⟩ := key_run H E assemble hE; exact ⟨c, xs, n, s, rs, st, h.1, h'⟩⟩

theorem signed_some {Γ : Engine.Suite} {s s1 m r σ} (h : Gives (Γ.finish H (E s.rho) s.t s1 r (muOf H E s m)) (some σ)) :
    ∃ w, signed H E Γ s s1 m r = some (σ, w) := by
  unfold Gives muOf at h; unfold signed
  simp only [h]; exact ⟨_, rfl⟩
theorem first_one {β γ : Type} {f : β → Option γ} {r : β} {y : γ} (h : f r = some y) : [r].findSome? f = some y := by simp [h]
theorem ready_one {Γ : Engine.Suite} {A} {τ : ℕ → Fq} {τ' r} (e : ∀ i : Fin Γ.len, τ (2944 + i) = τ' i) (h : Gives (Γ.prepare A τ') (some r)) :
    ((List.range 1).filterMap fun b => (Γ.prepare A fun i => τ (2944 + Γ.len * b + i)).run.2) = [r] := by
  unfold Gives at h
  simp [funext e, h]
attribute [local irreducible] Circuit.finish Circuit.prepare
/-- Under oracles of the game that meet all premises and a correct decoder, four honest parties that hold true shares of the key `k`
lock a batch, take an approved message and sign it: the coordinator gives what `assemble` forms from a signature that the stock
verifier accepts. -/
theorem signs_once (hE : ∀ rho, Ends rho) (ha : ∀ pk ct z w, (assemble pk ct z w).isSome) (k : Circuit.KeyDraw) (ctx m : Bytes)
    (hc : ctx.length ≤ 255) (hm : m.length < 2 ^ 31) : ∃ κ g x me link fresh dec s, ∃ P : Fin 1280 → Fq[X],
    let O := oracles κ g; let pk := PK.of (s.rho, E s.rho) s.t
    Sound O ∧ Keeps dec ∧ (∀ f n l, Points (l.map (·.1)) → Decodes f n l (dec f n l)) ∧ Committed O x me link fresh ∧
    x.who.T = 3 ∧ x.who.f = 1 ∧ x.sharing = some s ∧ s.rho = k.2.2 ∧ s.t = image (E k.2.2) k.key ∧
    (∀ j, (P j).natDegree ≤ 1 ∧ (P j).eval 0 = modq k.key.1 j) ∧ ∃ c xs n n' b t σ w,
      start O x me link fresh (fun i => some ⟨s, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), link i⟩) = some (c, xs) ∧
      let r := drive O H E Ends dec assemble me n c xs; let y := r.2.1.sign O (formatted ctx m) [] []
      r.1 = .ready ∧ y.1 = true ∧ (drive O H E Ends dec assemble me n' y.2 fun i => (r.2.2 i).approve O ctx m).1 = .signature b t ∧
        assemble pk.encode σ.ct σ.z w = some b ∧ Env.closed.Pr (accepts (fun x => pure (H x)) 55 pk (formatted ctx m) σ) = 1 := by
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let s : Sharing := ⟨k.2.2, image (E k.2.2) k.key, zeros 64⟩
  obtain ⟨τ', r, σ, h1, -, h2, -⟩ := Circuit.Witness.signs_somewhere H (E s.rho) k (muOf H E s (formatted ctx m))
  let x : Task := ⟨.sign, committee, some s, 1, 1, false, none⟩
  let τ (t : ℕ) : Fq := Circuit.nth τ' (t - 2944)
  have v : x.Valid (world τ) := ⟨valid τ, by simp [x], by simp [x], by simp [x], by simp [x], nofun, fun _ => by simp [x]⟩
  let P (j : Fin 1280) : Fq[X] := X + C (k.material.s1 j)
  obtain ⟨c', xs, st, hl, h⟩ := signs (O := world τ) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := assemble) x me link fresh _ s _ k.material P ctx m (sound _) keeps rfl rfl
    (committed _ rfl v) hc hm hk (hf E k) fun j => ⟨(natDegree_X_add_C _).le, by simp [P]⟩
  obtain ⟨b1, b2, b3⟩ := start_batch (sound _) st
  replace hl : c'.batch.listed = upTo 4 := hl
  have len : c'.batch.len = 46690 := by
    rw [b3, hl]
    show (2944 + 1 * 137077) ⌈/⌉ ((if Kind.sign = .sign then 4 else 3) - 1) + 16 = 46690
    simp [Nat.ceilDiv_eq_add_pred_div]
  obtain ⟨n, -, h3, -, h4, h5⟩ := (h (headed _ _ _)).resolve_left (not_zero _ _ _ (.inr (not_coin (shape_sign H x _ _ _ _ (by simp [x]) _).1)))
  have g1 : Gives (x.suite.prepare (E s.rho) τ') (some r) := (show Gives (Circuit.prepare _ τ') (some r) from h1)
  have g2 : Gives (x.suite.finish H (E s.rho) s.t k.material.s1 r (muOf H E s (formatted ctx m))) (some σ) :=
    (show Gives (Circuit.finish H _ _ (modq k.key.1) r _) (some σ) from h2)
  obtain ⟨w, hw⟩ := signed_some H E g2
  have one := ready_one (τ := clear (world τ) x link fresh c'.batch) (fun i => by
    have hi : i.val < 137077 := i.2
    rw [clear_eq _ _ hl b2 b1 (by omega) (by omega)]
    simp only [τ, Nat.add_sub_cancel_left, Circuit.nth, dif_pos hi]
    rfl) g1
  rw [show x.attempts = 1 from rfl, one] at h4 h5
  obtain ⟨n', -, h5⟩ := h5 (List.cons_ne_nil _ _)
  rw [show List.findSome? (signed H E x.suite s k.material.s1 (formatted ctx m)) [r] = some (σ, w) from first_one hw] at h5
  obtain ⟨acc, t, -, h5⟩ := h5
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ha (PK.of (s.rho, E s.rho) s.t).encode σ.ct σ.z w)
  rw [hb] at h5
  exact ⟨_, _, x, me, link, fresh, decoder, s, P, sound τ, keeps, decodes, committed _ rfl v, rfl, rfl, rfl, rfl, rfl,
    fun j => ⟨(natDegree_X_add_C _).le, by simp [P, Circuit.KeyDraw.material]⟩, c', xs, n, n', b, t, σ, w, st, h3,
    h4.2 (List.cons_ne_nil _ _), h5, hb, acc⟩
/-- With party 4 absent from the start, the three others are listed, and they lock a batch under a generated key. -/
theorem three_lock : ∃ κ g x me link fresh dec held s, let O := oracles κ g
    Sound O ∧ Keeps dec ∧ Committed O x me link fresh [1, 2, 3] ∧ x.who.all = [1, 2, 3, 4] ∧ x.who.T = 3 ∧ x.sharing = some s ∧
    ∃ c xs n, start O x me link fresh held [1, 2, 3] = some (c, xs) ∧ c.batch.listed = [1, 2, 3] ∧
      (drive O H E Ends dec assemble me n c xs).1 = .ready := by
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  let k : Circuit.KeyDraw := (0, 0, 0)
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let s : Sharing := ⟨k.2.2, image (E k.2.2) k.key, zeros 64⟩
  let x : Task := ⟨.sign, committee, some s, 1, 1, false, none⟩
  have v : x.Valid (world 0) := ⟨valid 0, by simp [x], by simp [x], by simp [x], by simp [x], nofun, fun _ => by simp [x]⟩
  let P (j : Fin 1280) : Fq[X] := X + C (k.material.s1 j)
  have hC : Committed (world 0) x me link fresh [1, 2, 3] := (committed _ rfl v).fewer (show [1, 2, 3].Sublist [1, 2, 3, 4] by decide) le_rfl
  obtain ⟨c, xs, st, hl, h⟩ := signs (O := world 0) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := assemble) x me link fresh _ s _
    k.material P [] [] (sound _) keeps rfl rfl hC (by simp) (by simp) hk (hf E k) fun j => ⟨(natDegree_X_add_C _).le, by simp [P]⟩
  obtain ⟨n, -, h3, -⟩ := (h (headed _ _ _)).resolve_left (not_zero _ _ _ (.inr (not_coin (shape_sign H x _ _ _ _ (by simp [x]) _).1)))
  exact ⟨_, _, x, me, link, fresh, decoder, _, s, sound _, keeps, hC, rfl, rfl, rfl, c, xs, n, st, hl, h3⟩
end Gyre.Party.Witness
