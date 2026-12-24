import Refine.PingoHelped.Witness.AheadHelper
import Refine.PingoHelped.Witness.Active
/-! # Helpers ahead: a signer replies to the steps of a block, in both forms -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Ahead (Holder Form getAll sure' Ready Kept)
open List (range ofFn)
open Refine.Pingo.Signer (entryWidths)
open Pl

/-- One step on block 2 replies, and leaves it in a state that meets Q. -/
def Moves (f : Ready → ℕ → Ahead.Block → P (Bytes × Ahead.Block)) (r r' : Ready) : Prop :=
  ∃ m y : Bytes, Holder.blocking (fun r _ => r) f m (.ready r) = some (.ok y, .ready r') ∧ y ≠ []
theorem moves {f : Ready → ℕ → Ahead.Block → P (Bytes × Ahead.Block)} {r : Ready} {u m} {Q : Ahead.Block → Prop} (hx : r.x.blocks = [.used, .used, u])
    (h : EndsIn (f r 2 u) m fun y => y.1 ≠ [] ∧ Q y.2) : ∃ u', Moves f r (Holder.put r 2 u') ∧ (Holder.put r 2 u').x.blocks = [.used, .used, u'] ∧ Q u' := by
  obtain ⟨y, ⟨t, e⟩, h1, h2⟩ := h
  obtain ⟨s1, s2, s3⟩ := split_two (2 : Serial) m
  replace s1 : ¬ (two 2 ++ m).length < 2 := s1
  replace s2 : number ((two 2 ++ m).take 2) = 2 := s2
  replace s3 : (two 2 ++ m).drop 2 = m := s3
  refine ⟨y.2, ⟨two 2 ++ m, y.1, ?_, h1⟩, by rw [Holder.put, hx]; rfl, h2⟩
  simp only [Holder.blocking, if_neg s1, s2, s3, hx]
  rw [if_neg (by simp), show [Ahead.Block.used, .used, u][2]! = u from rfl, e]; rfl
theorem filled {a b : Bytes} (h : a.length ≠ 0) : a ++ b ≠ [] := fun e => h (by rw [(List.append_eq_nil_iff.1 e).1]; rfl)
theorem tail_ne (a : Bytes) (x) : a ++ putBits (.replicate 1280 23) x ≠ [] := List.ne_nil_of_length_pos (by
  rw [List.length_append, putBits_length, List.sum_replicate, smul_eq_mul]; omega)

section One
variable (H : Holder triangle) {c : Core} (h1 : H.Z.blocks = 1) (h2 : H.Z.attempts = 1) (hj : H.K.j.val = 2) (ha : H.K.active = [0, 1, 4])
  (hp : H.K.part 0 = some (0, 0)) (r : Ready)
/-- A proof of zeros, and the roots that fit it. -/
def proof₁ (Z : Form) : Bytes := .replicate 32 0 ++ ([] ++ (putSigned (entryWidths triangle) (masked₀ triangle) ++ (two 0 ++ (List.replicate Z.shown 0).flatMap putF)))
def roots₁ (pid : Bytes) : List (List ℤ × List Bytes) :=
  [0, 1, 4].map fun i => ([], [[], [], leafName (input pid [2, i]) 0 (.replicate 32 0) ((masked₀ triangle).take 258)])
def call₁ (Z : Form) : Bytes := two 0 ++ (.replicate 48 0 ++ ((range 3).flatMap (fun i => two (if i = 0 then triangle.row.v0 else 0)) ++ (proof₁ Z ++ proof₁ Z)))
include hj in
theorem listed_eats (x : Bytes) : Eats (H.listed x) (x ++ x) [x, x, x] := by
  have := (Eats.take (n := x.length * (triangle.row.active - 1)) (m := x ++ x) (by rw [List.length_append]; show _ = _ * 2; omega)).last
    (f := fun y => (Ahead.cut (triangle.row.active - 1) x.length y).insertIdx H.K.j x)
  rw [show Ahead.cut (triangle.row.active - 1) x.length (x ++ x) = [x, x] by show [_, _] = _; simp, show [x, x].insertIdx H.K.j x = [x, x, x] by rw [hj]; rfl] at this
  exact this
include h1 h2 hj ha
theorem called_ends (hc : r.x.coins = [0, 0, 0]) (hr : r.roots = roots₁ r.x.pid) (p : Kept) (k : p.k = 0 ∧ p.hash = .replicate 48 0 ∧ p.sent = 0 ∧ p.proof = proof₁ H.Z) :
    ∃ v, Ends (H.called (picking c) r 2 p) (call₁ H.Z) v := by
  obtain ⟨d, hd⟩ := exists_derived triangle_row
  have dz : H.Z.depth = 0 := by simp [Form.depth, h1, h2]
  have rd : Eats (Ahead.readProof H.Z triangle) (proof₁ H.Z) ⟨.replicate 32 0, [], masked₀ triangle, 0, .replicate H.Z.shown 0⟩ := by
    unfold Ahead.readProof
    rw [dz]
    refine (Eats.take (by simp)).bind ((Eats.take (n := 64 * 0) (m := []) rfl).bind ((Eats.signed _ fun n h => ((widths_pos hd).2 n h).1).bind ((Eats.score (by norm_num)).bind
      ((Eats.take (by simp [Pl.putF_length, mul_comm])).bind1 (eats_sure ?_).last))))
    simpa using getAll_put (.replicate H.Z.shown 0)
  have at0 : Eats H.key.attempt (two 0) 0 :=
    (Eats.num (by norm_num)).bind1 (Eats.bind0 (f := fun _ => Pure.pure 0) (Eats.need (show 0 < H.Z.attempts by omega)) (.pure 0))
  suffices EndsIn (H.called (picking c) r 2 p) (call₁ H.Z) fun _ => True from this.imp fun _ h => h.1
  unfold Holder.called
  rw [k.2.2.2]
  have sc : Eats (Pingo.many triangle.row.active score') ((range 3).flatMap fun i => two (if i = 0 then triangle.row.v0 else 0))
      ((range 3).map fun i => if i = 0 then triangle.row.v0 else 0) := Eats.many 3 _ (fun i => if i = 0 then triangle.row.v0 else 0) fun i => .score (by split <;> decide)
  refine at0.thenIn ((Eats.take (by simp)).thenIn (sc.thenIn ?_))
  refine (listed_eats H hj _).doneIn ((Eats.need ⟨k.1.symm, k.2.1.symm, by rw [hj, k.2.2.1]; rfl, by
    unfold Holder.window Pingo.Signer.Window
    rw [hc, show H.key.size = 1 from h2]
    unfold Coin.Row.InWindow Coin.total
    dsimp only
    decide +kernel⟩).then0In ?_)
  generalize proof₁ H.Z = q at rd
  generalize hy : Ahead.Proof.mk _ _ _ _ _ = y at rd
  refine Eats.then0In (v := ([q, q, q].zipIdx.map fun _ => y)) (Eats.mapM0 _ _ fun a m => ?_) (EndsIn.pure (Q := fun _ => True) trivial)
  obtain rfl : a.1 = q := by simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> rfl
  refine rd.within.bind0 ((Eats.need ?_).bind0 ?_)
  · rw [dz, hr, h1, ha, ← hy, roots₁]
    have : a.2 = 0 ∨ a.2 = 1 ∨ a.2 = 2 := by have := List.snd_lt_of_mem_zipIdx m; simp at this; omega
    generalize (masked₀ triangle) = w
    have one (s y) : climb (nodeOf s) (2 ^ 0 + (2 % 1 * H.Z.attempts + 0)) y (List.map (fix 64) []) = pure y := rfl
    rw [one]
    rcases this with e | e | e <;> rw [e] <;> rfl
  · split
    · exact (Eats.ends rfl).bind0 ((Eats.need rfl).bind0 (.pure _))
    · exact .pure _
omit h1 h2 hj in
theorem twists_end (w) (k : ℕ) : ∃ v, Eats (H.K.active.zipIdx.mapM fun (i, a) => if a = H.K.j then pure w else ends ((picking c).twist r.tr 2 k i)) [] v :=
  ⟨_, Eats.mapM0 _ (fun x => if x.2 = H.K.j.val then w else twist₀) fun x _ => by dsimp only; split <;> [exact .pure _; exact .ends rfl]⟩
omit h1 h2 hj ha in
include hp in
theorem answer_moves (vw ct n) : EndsIn (H.answer r 2 (.opened vw ct n)) (putF 0 ++ .replicate 32 0) fun y => y.1 ≠ [] ∧ y.2 = .used :=
  .get ((Eats.element 0).thenIn ((Eats.take (by simp)).doneIn ((Eats.orElse hp).then0In (.pure ⟨tail_ne _ _, rfl⟩))))
omit h1 h2 hj ha in
include hp in
theorem score_moves (fresh) (z : Attempt) (z1 : z.void = false) (z2 : z.latent = latent₀) {ct mu cms padded sd cells n i} (ls : sd.length = 48)
    (ec : opened r.x.pid 2 H.K.active cms padded ((range 3).map fun _ => sd) = .ok cells)
    (es : Pingo.Signer.scoreOf triangle 0 pick₀ latent₀ (H.key.draws r.x.pid 2 7 fresh) 0 = some (some n, i)) :
    EndsIn (H.score (picking c) r 2 fresh (.bound [z] ct mu cms padded)) ((range 3).flatMap fun _ => sd) fun y =>
      y.1 ≠ [] ∧ ∃ sent, y.2 = .scored [z] ct [some (pick₀, n)] sent := by
  refine (Eats.orElse hp).then0In ((Eats.many 3 _ (fun _ => sd) fun _ => .take ls).doneIn ((eats_sure ec).then0In ?_))
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, z1, z2, picking, constant, Bool.false_eq_true, if_false, bind_assoc]
  exact (Eats.ends es).then0In ((Eats.orElse rfl).then0In (.pure ⟨filled (by rw [two_length]; decide), _, rfl⟩))
omit h1 h2 hj ha in
theorem covered_ne (x) (e : F) (l) : H.covered x ([e], l) ≠ [] := filled (by
  rw [show Ahead.padded _ _ _ _ [e] = [_] from rfl, List.flatMap_singleton, Pl.putF_length]; decide)
end One

theorem early {K : Signer triangle} {τ π} (hπ) (coin : Bool) (core : Core) (ha : K.active = [0, 1, 4]) (hj : K.j.val = 2) (hp : K.part 0 = some (0, 0))
    (k4 : K.party K.j = 4) (k5 : K.pair K.j = .replicate 32 0) : let H : Holder triangle := ⟨K, τ, π, hπ, ⟨coin, 3, 1, 1⟩⟩; let O := picking core
    ∃ (r₀ r₁ r₂ r₃ : Ready) (m m' y fresh : Bytes), Holder.pooling H.ready m (.echoed r₀) = some (.ok [], .ready r₀) ∧
      Moves (H.commit O · · fresh) r₀ r₁ ∧ H.approve H.K.kid H.K.signers H.K.active H.party [] [] m' (.ready r₁) = some (.ok y, .ready r₂) ∧
      Moves (H.score O · · fresh) r₂ r₃ ∧ ∃ a ct c sent, r₃.x.blocks[2]? = some (.scored a ct [some c] sent) := by
  intro H _
  obtain ⟨u, hu⟩ := score_ends
  obtain ⟨pid, fresh, ef⟩ : ∃ pid fresh : Bytes, H.key.draws pid 2 7 fresh = scoreFlow :=
    ⟨.replicate 64 0, .replicate 32 0, by rw [Pingo.Signer.draws, scoreFlow, ← k5, ← k4]; rfl⟩
  rw [← ef] at hu
  obtain ⟨padded, lp, w, ew⟩ : ∃ padded : Bytes, padded.length = 1920 ∧ ∃ w, getBits (.replicate 1536 10) padded = some w := by
    have e : (List.replicate 1536 10).sum = 8 * 1920 := by rw [List.sum_replicate]; rfl
    exact ⟨putBits (.replicate 1536 10) [], by rw [putBits_length, e], _,
      if_pos ⟨putBits_length .., by rw [e, ← pow256]; exact (number_lt _).trans_eq (by rw [putBits_length, e])⟩⟩
  let r₀ : Ready := ⟨⟨pid, [], [], [], [], [.used, .used, .rooted []]⟩, [], []⟩
  let sd := read (H.key.draws pid 2 5 fresh) 0 48
  let cm (i : ℕ) := commitment (input pid [2, i]) sd
  have lc (i) : (cm i).length = 64 := read_length ..
  have ls : sd.length = 48 := read_length ..
  obtain ⟨u₁, m₁, b₁, z, z1, z2, rfl⟩ := moves (f := (H.commit (picking core) · · fresh)) (r := r₀) (m := [])
    (Q := fun y => ∃ z : Attempt, z.void = false ∧ z.latent = latent₀ ∧ y = .committed [z] sd (cm 4)) rfl (by
      have fx : H.key.fixes (picking core) pid 2 [] = some [(fixed₀, read (H.key.draws pid 2 4 []) 0 32)] := rfl
      refine ⟨_, ⟨_, by rw [Holder.commit, done_nil, show H.K.part 0 = _ from hp, some_next, fx, ends_next]; rfl⟩, filled ?_,
        ⟨fixed₀, _, false, latent₀, 0⟩, rfl, rfl, by rw [← k4]; rfl⟩
      rw [commitment, Glaze.digest, read_length]; decide)
  obtain ⟨mu, emu⟩ : ∃ mu, muOf K.tr [] [] = some mu := ⟨_, if_pos (by simp)⟩
  obtain ⟨u₂, ⟨m', y, m₂, -⟩, b₂, ct, rfl⟩ := moves (f := fun r b => H.reveal r b (some mu)) (m := (cm 0 ++ (cm 1 ++ cm 4)) ++ padded)
    (Q := fun y => ∃ ct, y = .bound [z] ct mu (cm 0 ++ (cm 1 ++ cm 4)) padded) b₁ ((Eats.orElse rfl).then0In
      ((Eats.take (by simp [lc]; rfl)).thenIn ((Eats.take (n := 1 * 1920) lp).doneIn ((Eats.need (by
        rw [show H.K.j.val = 2 from hj, ← List.append_assoc, List.drop_left' (by simp [lc]), List.take_of_length_le (lc 4).le])).then0In
        (.pure ⟨List.ne_nil_of_length_pos (show 0 < sd.length by omega), _, rfl⟩)))))
  obtain ⟨cells, ec⟩ : ∃ cells, opened pid 2 K.active (cm 0 ++ (cm 1 ++ cm 4)) padded ((range 3).map fun _ => sd) = .ok cells := by
    unfold opened
    simp only [lp, show 1920 / 1920 * 1536 = 1536 from rfl, ew, formed, Option.elim, ha]
    refine ⟨_, if_pos fun a h => ?_⟩
    have h : a < 3 := h
    rcases a with _ | _ | _ | a
    · rw [Nat.mul_zero, List.drop_zero, List.take_left' (lc 0)]; rfl
    · rw [List.drop_left' (lc 0), List.take_left' (lc 1)]; rfl
    · rw [← List.append_assoc, List.drop_left' (by simp [lc]), List.take_of_length_le (lc 4).le]; rfl
    · omega
  obtain ⟨n, es⟩ : ∃ n, Pingo.Signer.scoreOf triangle 0 pick₀ latent₀ (H.key.draws pid 2 7 fresh) 0 = some (some n, u.2) := by
    have : Relation.whole (0 : Fin 128 → ℤ) = 0 := funext fun m => by simp [Relation.whole]
    rw [Pingo.Signer.scoreOf, if_pos, hu]
    · exact ⟨_, rfl⟩
    simp only [this, Relation.spin, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [zero_pow two_ne_zero, Finset.sum_const_zero]; exact sq_nonneg _
  obtain ⟨u₃, m₃, b₃, sent, rfl⟩ := moves (f := (H.score (picking core) · · fresh)) (m := (range 3).flatMap fun _ => sd)
    (Q := fun y => ∃ sent, y = .scored [z] ct [some (pick₀, n)] sent) b₂ (score_moves H hp _ fresh z z1 z2 ls ec es)
  refine ⟨r₀, _, _, _, _, m', y, fresh, ends_pooling (y := ([], _)) (.get ((Eats.need ?_).then0 ((Eats.need rfl).then0 (.pure ..)))), m₁,
    by rw [Holder.approve, if_pos ⟨rfl, rfl, rfl, rfl⟩, show muOf H.K.tr [] [] = _ from emu]; exact m₂, m₃, _, _, _, _, by rw [b₃]; rfl⟩
  rw [Eng.flat_length _ (fun q => H.tag r₀.x.pid r₀.tr q q H.K.j) 32 fun _ => read_length ..]
  have : K.j = (2 : Fin 5) := Fin.ext hj
  show ((List.finRange 5).filter (· ≠ K.j)).length * 32 = 32 * 4
  rw [this]; rfl
theorem late {K : Signer triangle} {τ π} (hπ) (coin : Bool) (core : Core) (ha : K.active = [0, 1, 4]) (hj : K.j.val = 2) (hp : K.part 0 = some (0, 0)) :
    let H : Holder triangle := ⟨K, τ, π, hπ, ⟨coin, 3, 1, 1⟩⟩; let O := picking core
    ∃ (r₀ r₁ r₂ r₃ : Ready) (p : Kept), r₀.x.blocks[2]? = some (.proved p) ∧
      (if coin then ∃ r, Moves (H.coin O) r₀ r ∧ Moves (fun _ _ => H.second) r r₁ else r₁ = r₀) ∧
      Moves (H.opening O) r₁ r₂ ∧ Moves H.answer r₂ r₃ := by
  intro H _
  let p : Kept := ⟨[], 0, .replicate 48 0, 0, proof₁ H.Z, twist₀, 0, ⟨0, 0, 0⟩, []⟩
  let r₀ : Ready := ⟨⟨[], [], [0, 0, 0], [], [], [.used, .used, .proved p]⟩, [], roots₁ []⟩
  obtain ⟨v, ev⟩ := called_ends (c := core) H rfl rfl hj ha r₀ rfl rfl p ⟨rfl, rfl, rfl, rfl⟩
  suffices ∃ r₁ r₂ vw ct n, (if coin then ∃ r, Moves (H.coin (picking core)) r₀ r ∧ Moves (fun _ _ => H.second) r r₁ else r₁ = r₀) ∧
      Moves (H.opening (picking core)) r₁ r₂ ∧ r₂.x.blocks = [.used, .used, .opened vw ct n] by
    obtain ⟨r₁, r₂, vw, ct, n, a, b, e⟩ := this
    obtain ⟨_, m, -⟩ := moves (f := H.answer) (Q := (· = .used)) e (answer_moves H hp r₂ vw ct n)
    exact ⟨r₀, r₁, r₂, _, p, rfl, a, b, m⟩
  cases coin
  · obtain ⟨u, m, b, vw, ct, n, rfl⟩ := moves (f := H.opening (picking core)) (r := r₀) (m := call₁ H.Z) (Q := fun y => ∃ vw ct n, y = .opened vw ct n) rfl (by
      unfold Holder.opening
      simp only [bind_assoc]
      refine .get ((Eats.need rfl).then0In (after ev fun s => ?_))
      obtain ⟨w, ew⟩ := twists_end (c := core) H ha r₀ p.twist v.1.call.k
      simp only [pure_bind]
      exact ew.thenIn (m' := s) (.pure ⟨covered_ne H _ _ _, _, _, _, rfl⟩))
    exact ⟨r₀, _, vw, ct, n, rfl, m, b⟩
  · obtain ⟨u, m, b, s, rfl⟩ := moves (f := H.coin (picking core)) (r := r₀) (m := call₁ H.Z) (Q := fun y => ∃ s, y = .coined p s) rfl
      ((Eats.need rfl).then0In (.get (after ev fun s => .pure ⟨covered_ne H _ _ _, _, rfl⟩)))
    obtain ⟨u', m', b', s', x, lx, ex, rfl⟩ := moves (f := fun _ _ => H.second) (m := putF 0)
      (Q := fun y => ∃ (s : Ahead.Seen) (x : List F), x.length = 11 ∧ s.second = x.flatMap putF ∧ y = .folded p s) b
      ((Eats.element 0).doneIn (.pure ⟨filled (by rw [Pl.putF_length]; decide), _, _, rfl, rfl, rfl⟩))
    obtain ⟨u'', m'', b'', vw, ct, n, rfl⟩ := moves (f := H.opening (picking core)) (m := s'.second ++ s'.second)
      (Q := fun y => ∃ vw ct n, y = .opened vw ct n) b' (by
      unfold Holder.opening
      simp only [bind_assoc]
      have g : getAll 11 s'.second = .ok x := by rw [ex, ← lx]; exact getAll_put x
      refine .get ((listed_eats H hj _).doneIn ((eats_sure (v := [x, x, x]) (by simp only [List.mapM_cons, List.mapM_nil, g]; rfl)).then0In ?_))
      simp only [pure_bind]
      obtain ⟨w, ew⟩ := twists_end (c := core) H ha _ p.twist s'.call.k
      exact ew.then0In (.pure ⟨covered_ne H _ _ _, _, _, _, rfl⟩))
    exact ⟨_, _, vw, ct, n, ⟨_, m, m'⟩, m'', b''⟩

/-- Under the premises on the key and the engine, with fixed draws, a fixed rotation and a steering that always picks, a signer replies
in either form to Ready, Commit, Reveal and Score in turn from some state after Echo, and from some ready state with a proved block to
Open and Answer, under the secret coin after Coin and the second part. -/
theorem aheadSigner (hw : Words64) (coin : Bool) : ∃ (Γ : Family) (key : glaze_helped.key.Key) (H : Holder Γ) (O : Outside) (live : _),
    IsKey key H.K ∧ MeetsEngine (partsOf key) O live ∧ key.group.val.plan.forms.val = 3 ∧ H.Z.coin = coin ∧ H.Z.Fine ∧ Ahead.Signs H.rig ∧
    (∃ (r₀ r₁ r₂ r₃ : Ready) (m m' y fresh : Bytes), Holder.pooling H.ready m (.echoed r₀) = some (.ok [], .ready r₀) ∧
      Moves (H.commit O · · fresh) r₀ r₁ ∧ H.approve H.K.kid H.K.signers H.K.active H.party [] [] m' (.ready r₁) = some (.ok y, .ready r₂) ∧
      Moves (H.score O · · fresh) r₂ r₃ ∧ ∃ a ct c sent, r₃.x.blocks[2]? = some (.scored a ct [some c] sent)) ∧
    ∃ (r₀ r₁ r₂ r₃ : Ready) (p : Kept), r₀.x.blocks[2]? = some (.proved p) ∧
      (if coin then ∃ r, Moves (H.coin O) r₀ r ∧ Moves (fun _ _ => H.second) r r₁ else r₁ = r₀) ∧
      Moves (H.opening O) r₁ r₂ ∧ Moves H.answer r₂ r₃ := by
  obtain ⟨key, σ, h₀, -⟩ := exists_key (Γ := triangle) hw triangle_row (fun _ => rfl) (⟨![0, 1, 4, 2, 3], by decide⟩ : Fin 5 ↪ Fin 5) (2 : Fin 5) true 0
    (by norm_num) .Triangle nofun sides public₁ (.new _)
  have h := formed_key h₀ rfl 3#u8 (by decide)
  obtain ⟨c1, c2, c3, c4, hc, -⟩ := Eng.ownEngine hw _ _ _ _ h.parts
  let core : Core := ⟨c1, c2, c3, c4⟩
  obtain ⟨τ, π, hπ⟩ := exists_field h.parts
  generalize hK : ({ signer (Γ := triangle) (⟨![0, 1, 4, 2, 3], by decide⟩ : Fin 5 ↪ Fin 5) (2 : Fin 5) σ true 0 with online := false } : Signer triangle) = K at h
  obtain ⟨ha, hj, hp, k4, k5⟩ : K.active = [0, 1, 4] ∧ K.j.val = 2 ∧ K.part 0 = some (0, 0) ∧ K.party K.j = 4 ∧ K.pair K.j = .replicate 32 0 := by
    subst hK; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  let H : Holder triangle := ⟨K, τ, π, hπ, ⟨coin, 3, 1, 1⟩⟩
  exact ⟨triangle, _, H, picking core, core.live, h, hc (picking core), rfl, rfl, by simp [H, Form.Fine], show K.j.val < 3 by omega,
    early hπ coin core ha hj hp k4 k5, late hπ coin core ha hj hp⟩

end Refine.PingoHelped.Witness
