import Refine.Glaze.Witness.Reach.Path
import Refine.Glaze.Proof.Carried.RoundBase
import Refine.Glaze.Proof.Honest.Local
import Refine.Glaze.Proof.Game.Series
/-! # The pool -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Reach
variable {o : Out} {w : Twist .spec} {z : Sealed} {K : Calls Y₀} {pub : Public × Pair} {dealt : Party row → Public × Ledger Y₀.G × Vault Y₀.G}
  (all : ∀ y, Coupled K (table o w z) pub dealt y) (hg : Y₀.Drawn (table o w z))
abbrev me : Party row := 0
theorem mine : HasSigner (Y := Y₀) me Finset.univ := ⟨Finset.notMem_empty _, Finset.mem_univ _, rfl, trivial⟩
abbrev Has (K : Calls Y₀) (g dealt pub) := Holds K g dealt pub me Finset.univ
@[irreducible] def zeros : List ℤ := List.ofFn fun _ : Fin 257 => 0
theorem zeros_eq : zeros = List.ofFn fun _ : Fin 257 => 0 := by unfold zeros; exact Eq.refl _
theorem zeros_map {f : ℤ → ℤ} (h : f 0 = 0) : zeros.map f = zeros := by rw [zeros_eq, List.map_ofFn]; exact congrArg _ (funext fun _ => h)
theorem zeros_at (n : ℕ) : zeros[n]! = 0 := by
  rw [zeros_eq, List.ofFn_const, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
def still : Fixed := ⟨zeros, zeros, 0, 0⟩
def set : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
theorem set_eq : across (G := Y₀.G) Finset.univ (·.val) = set := by decide
theorem nought_zero (σ) : (series σ).normal nought = 0 := by
  rw [(sameSeries σ).1 nought (by unfold Word.Kept nought; norm_num)]
  decide +kernel
theorem direction_zero : Sample.direction zeros = zeros := zeros_map (by rw [zero_mul]; decide)
/-- What stays of the pool until it is ready. -/
structure Base (p : Pool) : Prop where
  (id : p.id = str (0 : B32)) (set : p.set = set) (place : p.place = 0) (blocks : p.blocks = 1) (fixed : p.fixed[0]! = still)
  fresh : p.state[0]! = .fresh
def commitTo (X : Outer) (l : String) (j : ℕ) (x : Bytes) : Bytes := digest X.H l [str (0 : B32), two j, x]

theorem toss_fine {O Γ} {p : Pool} {m x a} (hl : p.link = .echoed) (h : p.secrets O "glaze/toss-commit" p.tossCommits m = .ok x) :
    ¬ Honest.Refuses (p.tossed O Γ m) a := by
  unfold Pool.tossed
  simp only [hl, h, Honest.lift_bind, Honest.err_bind, Honest.err_option, Honest.err_pure, and_false, exists_false, or_false, not_false_iff]
theorem check_fine {O κ} {p : Pool} {m x a t seed} (hl : p.link = .opened t) (h : p.secrets O "glaze/check-toss-commit" p.checkCommits m = .ok x) :
    ¬ Honest.Refuses (p.check O κ m seed) a := by
  unfold Pool.check
  simp only [hl, h, Honest.lift_bind, Honest.err_bind, Honest.err_option, Honest.err_pure, and_false, exists_false, or_false, not_false_iff]
theorem run_bind_ok {α β : Type} {x : Run α} {a} (h : x.run = some (.ok a)) (f : α → Run β) : (x >>= f).run = (f a).run := by
  rw [show x = pure a from h]; rfl

theorem fixed_still' {Y : Setup} (i u s S n) (h : u.fixing n = (fun _ => nought, 0, 0)) : fixedAt (Y := Y) i u s S n = still := by
  have e : (fun _ : Fin 257 => (series Y.shape).normal nought) = fun _ => 0 := funext fun _ => nought_zero _
  rw [fixedAt_eq, h]
  dsimp only
  rw [e, ← zeros_eq, direction_zero, zeros_map (f := (roundedUp · 68)) (show roundedUp 0 68 = 0 by norm_num [roundedUp]), ZMod.val_zero, still]
theorem fits_still {Y : Setup} (i u s S n) (h : fixedAt (Y := Y) i u s S n = still) : (entryAt i u s S n).1.Fits := fun t => by
  have : List.ofFn (entryAt i u s S n).1.a = List.ofFn fun _ : Fin 257 => 0 := by
    have := congrArg Fixed.a h
    dsimp only [fixedAt, still] at this
    rw [this, zeros_eq]
  rw [List.ofFn_injective this]; norm_num
attribute [local irreducible] Common.NoDraw Sealed.commit in
theorem commits {Y : Setup} (g : Y.Tables) (x : Sealed) (b : Name Y.G) : ∃ f, fixed (argued g) (x.commit b) = .pure f :=
  fixed_still _ _ (still_commit x b)
theorem started {Y : Setup} {K : Calls Y} {g pub dealt i S c₀} (all : ∀ y, Coupled K g pub dealt y) (hg : Y.Drawn g) (hρ : Y.ρ ∈ rows)
    (hi : HasSigner i S) (short : Short (Y.Δ.shape (Y.Δ.rest (dealt i).2.2.key S i))) (small : 1 * Y.ρ.K < 2 ^ 16) (caps : 1 * Y.ρ.K ≤ Y.n.Qa ∧ 0 < Y.Qr)
    (flat : ∀ seed n, (g (.inr (.pool seed 0 i 1))).1 n = (fun _ => nought, 0, 0)) (h₀ : Sim g pub dealt {} {} c₀) :
    ∃ p, Holds K g dealt pub i S p ∧ (p.id = str (0 : B32) ∧ p.blocks = 1 ∧ p.fixed[0]! = still ∧ p.state[0]! = .fresh) ∧ p.link = .started ∧
    p.tossSecret.length = 32 ∧ p.tossCommit = commitTo (K.X g 0) "glaze/toss-commit" i p.tossSecret ∧
    p.checkSecret.length = 32 ∧ p.checkCommit = commitTo (K.X g 0) "glaze/check-toss-commit" i p.checkSecret := by
  obtain ⟨r, hr, t₁, c₁, h₁⟩ := next all h₀ (.coins none ⟨.make 0 S 1 i 0, rfl⟩)
  have P₁ := Path.start.move _ hr
  rw [host, if_pos nofun] at hr
  obtain ⟨_, e, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
  rw [if_pos ⟨rfl, rfl, hi.2.2.1, small, hi.2.1, hi.1⟩] at P₁ h₁
  dsimp only at P₁ h₁
  let m := str (0 : B32) ++ two S.card ++ (across (G := Y.G) S (two ·)).flatten ++ two 1
  have op : opening₁ (Y := Y) S m = some (0, 1) := by
    rcases e : opening₁ (Y := Y) S m with _ | ⟨id, B⟩
    · exact (anyOf_none e (0, 1) ⟨by norm_num, rfl⟩).elim
    obtain ⟨hB, e⟩ := anyOf_some e
    obtain ⟨e1, e2⟩ := List.append_inj' e (by simp [two])
    obtain ⟨e1, -⟩ := List.append_inj' e1 rfl
    obtain ⟨e1, -⟩ := List.append_inj' e1 rfl
    have := congrArg number e2
    simp only [two, number_le] at this
    rw [List.ofFn_injective e1, show B = 1 by dsimp only at hB; omega]
  obtain ⟨r, hr, t₂, c₂, h₂⟩ := next all h₁ (.send i S (.start m))
  have P₂ := P₁.move _ hr
  rw [host, if_neg (not_not.2 hi)] at hr
  obtain ⟨seed, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  simp only [op] at hr
  rw [if_pos (by simpa using caps), if_neg one_ne_zero] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨v, hv⟩ : ∃ v, y.1 = some v := by
    unfold ideal₂ at hy
    simp only [update_self, hi.2.1, Finset.notMem_empty, not_false_eq_true, and_self, if_true] at hy
    obtain ⟨u, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    exact ⟨_, congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 hy)⟩
  obtain ⟨f₀, out, σ', f0, st, e1, e2⟩ := runs_support hr h₂.sound
  obtain rfl := f0 Bool.false_ne_true
  obtain ⟨k1, k2, k3, k4⟩ := h₁.keys i
  let u := supplied g i seed (.inr (.pool1 0 S 1))
  choose f hf using fun b => commits g (blockAt g i u (c₁.state i) 0 S b) (0, i, b)
  obtain ⟨-, make⟩ := make_text i u (c₁.state i) 0 S 1 (K.reads _ 1 hg) hρ (dealt i) k3 short seed rfl small v hf fun _ => 0
  have fx (n) (hn : n < 1 * Y.ρ.K) : fixedAt i u (c₁.state i) S n = still := fixed_still' i u _ S n ((dif_pos hn).trans (flat ..))
  rw [if_pos fun n hn => fits_still i u _ S n (fx n hn)] at make
  generalize hP : poolAt (g := g) i u (c₁.state i) 0 S 1 v f
    (programsFor (K.X g 1) (dealt i) i S fun _ => 0).H = P at make
  have pc : (delivered g dealt (K.X g 1) i S 0 1 v).shares = P.coins := by
    rw [← hP]
    exact List.map_congr_left fun n hn => by
      rw [← k4]; exact congrArg coin (if_pos (List.mem_range.1 hn)).symm
  have adm := admit_text i 0 S 1 (K.X g 1) hρ (dealt i) (fun _ => 0) hi (by norm_num) one_pos
    (σ := ⟨some (delivered g dealt (K.X g 1) i S 0 1 v), none, none⟩) (c := P.coins)
    (by rw [← hP]; exact (List.length_map _).trans List.length_range) nofun (by rw [← pc]; simp only [delivered])
  have pid : P.id = str (0 : B32) ∧ P.set = across (G := Y.G) S (·.val) ∧ P.place = (across (G := Y.G) S (·.val)).idxOf i.val :=
    hP ▸ ⟨rfl, rfl, rfl⟩
  rw [pid.1, pid.2.1, pid.2.2] at make
  rw [hv] at st
  simp only [Request.call, Signer.step, Signer.start, Option.map_some, m, adm, Run.keep] at st
  erw [run_bind_ok make] at st
  have dg (l) (hl : l ≠ "glaze/commit") (x : B32) (y : Dig) (h : ∀ B, str y = digest (K.X g B).H l [str (0 : B32), two i, str x]) :
      digest (programsFor (K.X g 1) (dealt i) i S fun _ => 0).H l [str (0 : B32), two i, str x] =
        commitTo (K.X g 0) l i (str x) := by rw [prog_digest _ _ _ _ _ hl, ← h 1, h 0]; rfl
  refine ⟨P, ⟨r.2, t₂, c₂, P₂, h₂, e2.trans (by cases out <;> rfl), by rw [e1, ← (Prod.mk.inj (Option.some.inj st)).2]⟩, ?_⟩
  subst hP
  have := (row_facts hρ).1
  exact ⟨⟨rfl, rfl, (range_at _ (by omega)).trans (fx 0 (by omega)), rfl⟩, rfl, str_length _,
    dg _ (by decide) _ _ fun B => (K.reads _ B hg).gives (.inl (.inr (.inl (.inr (.tossCommit 0 i _))))), str_length _,
    dg _ (by decide) _ _ fun B => (K.reads _ B hg).gives (.inl (.inr (.inl (.inr (.checkCommit 0 i _)))))⟩

include all hg
omit hg in
theorem plain {p} (h : Has K (table o w z) dealt pub p) (x : Request) (hx : ¬ (x matches .start _ | .answer _)) (ht : ¬ Tailed x)
    (F : Outside → B32 → Pool → Run (Bytes × Pool)) (P : Pool → Prop)
    (e : ∀ O seed σ, Signer.step O (Y₀.numbers (K.X (table o w z) 0) (dealt me).1)
      (keyFor (K.X (table o w z) 0) (dealt me) me Finset.univ) σ (x.call (str seed)) = σ.onPool fun p => Run.keep p (F O seed p))
    (no : ∀ seed a, ¬ Honest.Refuses (F (programsFor (K.X (table o w z) 0) (dealt me) me Finset.univ fun _ => 0) seed p) a)
    (yes : ∀ seed out p', (F (programsFor (K.X (table o w z) 0) (dealt me) me Finset.univ fun _ => 0) seed p).Gives (out, p') → P p') :
    ∃ p', Has K (table o w z) dealt pub p' ∧ P p' :=
  h.step all mine le_rfl x hx (fun f seed p => Run.keep p (F (programsFor _ _ _ _ f) seed p)) P (fun _ _ _ => e ..) fun f seed y p' f0 k => by
    rw [f0 ht] at k
    rcases Honest.keep_split k with ⟨a, -, k⟩ | ⟨a, -, k⟩
    exacts [(no _ _ k).elim, yes _ _ _ k]

theorem ready (keys : Keys (Y := Y₀) dealt) {c₀} (h₀ : Sim (table o w z) pub dealt {} {} c₀) : ∃ p t, Has K (table o w z) dealt pub p ∧ Base p ∧ p.toss = some t ∧
    t.links = .replicate 12 0 ∧ ∀ l < 8, l ≠ 0 → p.roots[l]! = str (0 : Dig) := by
  obtain ⟨p, h, ⟨b1, b2, b3, b4⟩, hl, s1, c1, s2, c2⟩ := started all hg row_mem mine (keys.passes me _ mine).1 (by decide) (by decide) (fun _ _ => rfl) h₀
  set X := K.X (table o w z) 0
  set O := programsFor X (dealt me) me Finset.univ fun _ => 0
  have dg (l) (hl : l ≠ "glaze/commit") (j x) : commitTo X l j x = digest O.H l [str (0 : B32), two j, x] := (prog_digest _ _ _ _ _ hl _).symm
  have m0 : 0 ∈ set := by decide
  obtain ⟨_, _, _, _, r, _, -, -, -, -, -, sz, L⟩ := h.live mine
  have b : Base p := ⟨b1, L.named.2.1.trans set_eq, by rw [L.named.2.2.1, L.named.2.1, set_eq]; rfl, b2, b3, b4⟩
  have n12 : p.coins.length = 12 := by rw [L.lengths.1, sz, ← L.named.2.2.2, b.blocks]; rfl
  let root' (j : ℕ) := if j = 0 then root p.tree else str (0 : Dig)
  let at' (l : Link) : Pool := { p with
    roots := set.map root', tossCommits := set.map (commitTo X "glaze/toss-commit" · p.tossSecret)
    checkCommits := set.map (commitTo X "glaze/check-toss-commit" · p.checkSecret), link := l }
  have sec (k l) (hl : l ≠ "glaze/commit") (x : Bytes) (hx : x.length = 32) :
      (at' k).secrets O l (set.map (commitTo X l · x)) (set.map fun _ => x).flatten = .ok (set.map fun _ => x) := by
    simp only [dg l hl, ← b.id]
    exact Honest.secrets_eq (p := at' k) l (fun _ => x) b.set fun _ _ => hx
  -- Pool2
  have e2 := Honest.echo_eq root' (commitTo X "glaze/toss-commit" · p.tossSecret) (commitTo X "glaze/check-toss-commit" · p.checkSecret) b.set hl
    (fun j _ => ⟨by unfold root'; split <;> simp [← L.own.1], Honest.digest_length .., Honest.digest_length ..⟩) m0 b.place ⟨rfl, c1.symm, c2.symm⟩
  obtain ⟨_, h, rfl⟩ := plain all h (.echo _) Bool.false_ne_true Bool.false_ne_true (fun _ _ p => (p.echo _ : Except _ _)) (· = at' .echoed) (fun _ _ _ => rfl)
    (fun _ _ => by rw [e2, Honest.err_except]; nofun) fun _ _ _ k => by rw [e2, run_except] at k; exact (Prod.mk.inj (Except.ok.inj k)).2.symm
  -- Pool3
  obtain ⟨_, h, t, tl, rfl⟩ := plain all h (.toss (set.map fun _ => p.tossSecret).flatten) Bool.false_ne_true Bool.false_ne_true
    (fun O _ p => p.tossed O _ _) (fun q => ∃ t : Toss, t.links.length = 12 ∧ q = at' (.tossed t)) (fun _ _ _ => rfl)
    (fun _ _ => toss_fine rfl (sec _ _ (by decide) _ s1))
    fun _ _ _ k => by obtain ⟨-, _, t, -, -, tl, -, rfl⟩ := tossed_told k; exact ⟨t, by rw [tl, List.length_map]; exact n12, rfl⟩
  -- Pool4
  obtain ⟨_, h, rfl⟩ := plain all h (.link (putFours (.replicate 12 0))) Bool.false_ne_true Bool.false_ne_true (fun _ _ p => (p.openLinks _ : Except _ _))
    (· = at' (.opened { t with links := .replicate 12 0 })) (fun _ _ _ => rfl) (fun _ _ => by rw [Honest.openLinks_eq rfl (by simp [tl]), Honest.err_except]; nofun)
    fun _ _ _ k => by rw [Honest.openLinks_eq rfl (by simp [tl]), run_except] at k; exact (Prod.mk.inj (Except.ok.inj k)).2.symm
  -- Pool5
  obtain ⟨_, h, share, salt, sl, rfl⟩ := plain all h (.check (set.map fun _ => p.checkSecret).flatten) Bool.false_ne_true Bool.false_ne_true
    (fun O seed p => p.check O _ _ (str seed)) (fun q => ∃ share, ∃ salt : Bytes, salt.length = 32 ∧
      q = at' (.committed { t with links := .replicate 12 0 } share salt (checkCommit O.H p.id 0 share salt))) (fun _ _ _ => rfl)
    (fun _ _ => check_fine rfl (sec _ _ (by decide) _ s2))
    fun _ _ _ k => by obtain ⟨_, _, _, _, e, -, -, rfl, rfl⟩ := check_told k; cases e; exact ⟨_, _, Honest.read_length .., rfl⟩
  -- Pool6
  let shares (j : ℕ) := if j = 0 then share else if j = 1 then -share else 0
  have e6 := Honest.settle_eq (p := at' (.committed { t with links := .replicate 12 0 } share salt (checkCommit O.H p.id 0 share salt)))
    (fun j => checkCommit O.H p.id j (shares j) salt) b.set m0 b.place rfl fun _ _ => Honest.digest_length ..
  obtain ⟨_, h, rfl⟩ := plain all h (.settle (set.map fun j => checkCommit O.H p.id j (shares j) salt).flatten) Bool.false_ne_true Bool.false_ne_true
    (fun _ _ p => (p.settle _ : Except _ _))
    (· = at' (.settling { t with links := .replicate 12 0 } (set.map fun j => checkCommit O.H p.id j (shares j) salt))) (fun _ _ _ => rfl)
    (fun _ _ => by rw [e6, Honest.err_except]; nofun)
    fun _ _ _ k => by
      rw [e6, run_except] at k
      exact (Prod.mk.inj (Except.ok.inj k)).2.symm
  -- Pool7
  obtain ⟨s, t', c, a1, a2, a3, hp⟩ := h
  obtain ⟨s', t'', c', seed, f, y, a1', a2', f0, st, an⟩ := send all mine a1 a2 a3 le_rfl
    (.ready (set.map fun j => putF3 (shares j) ++ salt).flatten) Bool.false_ne_true
  rw [f0 Bool.false_ne_true, Request.call, Signer.step, Signer.ready, hp] at st
  dsimp only at st
  erw [Honest.opened_eq (O := O) (p := at' _) (set := set) shares (fun _ => salt) b.set (fun _ _ => sl) rfl] at st
  have z0 : (set.map shares).sum = 0 := by
    show share + (-share + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))) = 0
    simp
  simp only [z0, if_true] at st
  refine ⟨{ at' .ready with toss := some { t with links := .replicate 12 0 } }, { t with links := .replicate 12 0 },
    ⟨s', t'', c', a1', a2', an, by rw [← (Prod.mk.inj (Option.some.inj st)).2]⟩,
    ⟨b.id, b.set, b.place, b.blocks, b.fixed, b.fresh⟩, rfl, rfl, fun l hl n => ?_⟩
  show (set.map root')[l]! = _
  interval_cases l <;> first | rfl | exact (n rfl).elim
end Reach

end Refine.Glaze.Play
