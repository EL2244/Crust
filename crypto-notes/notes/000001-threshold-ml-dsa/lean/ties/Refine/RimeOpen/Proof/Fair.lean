import Refine.RimeOpen.Proof.JudgeCarry
import Refine.RimeOpen.Proof.JudgeTop
import Refine.RimeOpen.Proof.KeysTop
import Refine.RimeOpen.Proof.Session
/-! # From the claims on a signer and on the coordinator to Fair -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open Rime.OpenForm.Blame
open Common hiding fixed
open rime.judge (OpenSession)
attribute [local irreducible] gaussianSample sumTest keptOf vals uOf nsOf outsOf answersOf
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α β δ : Type} {O : Oracles φ κ} {g : Group (G φ κ)} {a : Held (G φ κ)}

theorem at_ok {e : Result α} {P : α → Prop} (h : e ⦃ r => P r ⦄) {r} (he : e = ok r) : P r := by subst he; exact (spec_ok _).1 h
theorem not_refuses {z : α} {w} : ¬ Refuses (.Ok z : Res α) w := by rintro ⟨_, h, -⟩; cases h
theorem gives_ok {z : α} {P} (h : Gives (.Ok z : Res α) P) : P z := by obtain ⟨_, e, h⟩ := h; cases e; exact h
theorem matches_ok {z : α} {o : Option β} {w P} (h : Matches (.Ok z : Res α) o w P) : ∃ y, o = some y ∧ P z y := by
  cases o with
  | none => exact (not_refuses h).elim
  | some y => exact ⟨y, rfl, gives_ok (P := (P · y)) h⟩
theorem can_step (v : δ) (x s) : Can (seenBy O a) (Open.step g a.toShare ⟨true, true, fun _ => true⟩ x s) (step O g a v x s) := by
  let _ : Form := { mode := .plain }
  have : askAt O a = seenBy O a := funext fun x => by cases x <;> rfl
  rw [step, OpenTie.runAs_eq, this]; exact can_value _ _ _
theorem each_slot {S : SignerSet (G φ κ)} {v : List (alloc.vec.Vec U8)} {f : Fin ℓ.n → Bytes} (h : Each v (listOf S.1) f) {j} (hj : j ∈ S.1) :
    slot S v j = f j := by
  have m : j ∈ listOf S.1 := by simp [listOf, hj]
  rw [slot, entry, show owned v = _ from h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf m]; rfl
theorem each_out {S : SignerSet (G φ κ)} {v : List (alloc.vec.Vec U8)} {f : Fin ℓ.n → Bytes} (h : Each v (listOf S.1) f) {j} (hj : j ∉ S.1) :
    slot S v j = [] := by
  have m : j ∉ listOf S.1 := by simp [listOf, hj]
  rw [slot, entry, show owned v = _ from h, List.idxOf_eq_length m, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]; rfl

theorem judged_commit {t : Record φ κ} {k} (h : Honest O g t a k a.i) (e : t.step = 0) (u) : let p := keptOf (seenBy O a) g a.toShare k
    Judged O g t a.i (t.request a.i) (.commit (p.1, p.2.1, p.2.2, u)) := judged_of O g t fun ok hc => by
  simp only [Record.request, e] at hc
  rw [h.handle.1] at hc
  exact Rime.OpenForm.Blame.judge_commit (τ := oracle O) (a := a) h.handle.2.2.2 hc
theorem judged_reveal {t : Record φ κ} {k} (h : Honest O g t a k a.i) (e : t.step = 2) {c} (hc : c ∈ (t.batch a.i).asked)
    (hn : ∀ j, ((vals (seenBy O a) g a.toShare k).nonce j).isSome) {sig : B 4627} (hs : φ.verify (φ.pub a.ks) (ascii "rime/open-65/session")
      (signed g.gid (a.i.val + 1) (cont (seenBy O a) g t.S c).ct) sig) : Judged O g t a.i (t.request a.i)
    (.reveal ((vals (seenBy O a) g a.toShare k).sd, nsOf (seenBy O a) g a.toShare k c.pick, sig)) := judged_of O g t fun ok hc' => by
  have hb : t.batch a.i = ⟨k.u, k.salt, k.S, some (keptOf (seenBy O a) g a.toShare k), some c, (t.batch a.i).sd⟩ := by
    rw [← h.handle.1, ← h.handle.2.1, ← h.handle.2.2.1, ← h.kept (by omega), ← hc]
  simp only [Record.request, e, show (t.batch a.i).asked = some c from hc] at hc'
  rw [hb] at hc'
  exact Rime.OpenForm.Blame.judge_reveal (τ := oracle O) (h.set ▸ h.mem) hn (by rw [h.key]) (by rw [h.set]; exact hs) hc'

theorem four_seeds {t : Record φ κ} {j r sd ns sig} (h : Judged O g t j r (.reveal (sd, ns, sig))) : (revealBytes (sd, ns, sig)).length = 4867 := by
  let _ : Form := { mode := .plain }
  have : ns.length = 4 := by
    unfold Judged at h
    generalize t.batch j = b at h
    obtain ⟨u, salt, S, _ | ⟨cm, sw, l⟩, _ | c, x⟩ := b <;> cases r <;> simp only [judge, value_bind, value_pure] at h <;>
      first | exact h.elim | exact h.1
  have e : ∀ l : List Seed, (l.flatMap B.bytes).length = 48 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, show (B.bytes a).length = 48 from List.length_ofFn, List.length_cons]; omega
  rw [revealBytes, List.length_append, List.length_append, e, this, show (B.bytes sd).length = 48 from List.length_ofFn,
    show (B.bytes sig).length = 4627 from List.length_ofFn]

variable [rime.Ext] {x : session.Signer} {y : group.Group} {R : Links φ κ} {J : OpenSession → Record φ κ → Prop} {S : SignerSet (G φ κ)}
/-- A call that passes took values that decode and pass, and one of them can be named. -/
theorem took {t : Record φ κ} {k v} {z : α} {x' kind next} (h : AtStep O g t J k v (.Ok z) x' kind next) :
    next ∧ ∀ i ∈ t.S.1, ∃ w, kind w ∧ valueBytes w = entry v.val (listOf t.S.1) i ∧ Judged O g t i (t.request i) w := by
  unfold AtStep at h
  split_ifs at h
  · exact (not_refuses h.1).elim
  · cases hv : (t.heard v).verdict fun i => t.Fails O g kind i (entry v.val (listOf t.S.1) i) with
    | none => rw [hv] at h; exact ⟨h, fun i hi => decodes O g (verdict_none (t.heard v) hv i hi)⟩
    | some w => rw [hv] at h; exact (not_refuses h.1).elim
theorem pick_values {γ : Type} {t : Record φ κ} {v : Slice (alloc.vec.Vec U8)} {kind : Value ℓ (φ.world κ) → Prop} (mk : γ → Value ℓ (φ.world κ))
    (hk : ∀ w, kind w → ∃ c, w = mk c) (h : ∀ i ∈ t.S.1, ∃ w, kind w ∧ valueBytes w = entry v.val (listOf t.S.1) i ∧ Judged O g t i (t.request i) w)
    (j : Fin ℓ.n) (own other : γ) (ho : j ∈ t.S.1 → valueBytes (mk own) = entry v.val (listOf t.S.1) j ∧ Judged O g t j (t.request j) (mk own)) :
    ∃ c : Fin ℓ.n → γ, t.Took O g v (fun i => mk (c i)) ∧ c j = own ∧ ∀ i ∉ t.S.1, i ≠ j → c i = other := by
  have (i : Fin ℓ.n) : ∃ c, (i ∈ t.S.1 → valueBytes (mk c) = entry v.val (listOf t.S.1) i ∧ Judged O g t i (t.request i) (mk c)) ∧
      (i = j → c = own) ∧ (i ∉ t.S.1 → i ≠ j → c = other) := by
    by_cases e : i = j
    · exact ⟨own, e ▸ ho, fun _ => rfl, fun _ n => (n e).elim⟩
    by_cases hi : i ∈ t.S.1
    · obtain ⟨w, a1, a2⟩ := h i hi; obtain ⟨c, rfl⟩ := hk w a1
      exact ⟨c, fun _ => a2, fun n => (e n).elim, fun n => (n hi).elim⟩
    · exact ⟨other, fun n => (hi n).elim, fun n => (e n).elim, fun _ _ => rfl⟩
  choose c h1 h2 h3 using this
  exact ⟨c, h1, h2 j rfl, h3⟩
theorem is_commit (w : Value ℓ (φ.world κ)) (h : (w matches .commit _) = true) : ∃ c, w = .commit c := by cases w <;> simp_all
theorem is_reveal (w : Value ℓ (φ.world κ)) (h : (w matches .reveal _) = true) : ∃ c, w = .reveal c := by cases w <;> simp_all
theorem is_sign (w : Value ℓ (φ.world κ)) (h : (w matches .sign _) = true) : ∃ c, w = .sign c := by cases w <;> simp_all

section
variable (hS : Signs O R x g a)
include hS
/-- What a Commit that passes gives. -/
theorem commit_ok {o f u b fr c o' m} (ho : R.offer g a o (f, u)) (e : open.Signer.open_commit x o b fr = ok (.Ok (c, o', m))) :
    (∃ (u' : Dig) (salt : Key) (S : SignerSet (G φ κ)), bytes b.val = commitRequestBytes u' salt S) ∧
    ∀ u' salt (S : SignerSet (G φ κ)), bytes b.val = commitRequestBytes u' salt S → u' = u ∧ a.i ∈ S.1 ∧
      let k : Token ℓ (φ.world κ) := ⟨f, u, salt, S⟩; let p := keptOf (seenBy O a) g a.toShare k
      (∀ j, ((vals (seenBy O a) g a.toShare k).nonce j).isSome) ∧ R.committed g a c k ∧ ∃ f', let n := uOf (seenBy O a) g a.toShare f'
        bytes m.val = commitBytes (p.1, p.2.1, p.2.2, n) ∧ R.offer g a o' (f', n) := by
  obtain ⟨h1, h2⟩ := at_ok (hS.commit o _ b fr ho) e
  refine ⟨by by_contra n; push_neg at n; exact not_refuses (h1 n), fun u' salt S eb => ?_⟩
  have h := h2 u' salt S eb
  by_cases c1 : a.i ∉ S.1
  · rw [if_pos c1] at h; exact (not_refuses h).elim
  by_cases c2 : u' ≠ u
  · rw [if_neg c1, if_pos c2] at h; exact (not_refuses h).elim
  rw [if_neg c1, if_neg c2] at h
  obtain rfl : u' = u := not_not.1 c2
  obtain ⟨rep, h1, h2, ⟨k, h3, h4⟩, o2, h5, h6⟩ := matches_ok h
  rcases Rime.OpenForm.Blame.step_commit (can_step (O := O) (g := g) (a := a) (seed fr) (.commit u' salt S) (ofOffer (f, u'))) with
    c | ⟨f1, e1, hi, c | ⟨hn, f', c⟩⟩
  · rw [c] at h1; cases h1
  · rw [c] at h1; cases h1
  · cases e1
    rw [c] at h1 h3 h5; cases h1; cases h3; cases h5
    exact ⟨rfl, hi, hn, h4, f', h2, h6⟩
theorem offered {o h} (ho : Offered x o h) : h.length = 64 ∧ ∃ f, R.offer g a o (f, uOf (seenBy O a) g a.toShare f) := by
  induction ho with
  | @first f o m e =>
    obtain ⟨u, h1, o', h2, h3⟩ := at_ok (hS.offer f) e
    obtain ⟨h5, h4⟩ := gives_ok h3
    rcases Rime.OpenForm.Blame.step_offer (can_step (O := O) (g := g) (a := a) (seed f) .offer ⟨none, none⟩) with c | ⟨-, f', c⟩
    · rw [c] at h1; cases h1
    · rw [c] at h2; cases h2; exact ⟨by rw [h5]; exact List.length_ofFn, f', h4⟩
  | @next o h b f c o' m _ e ih =>
    obtain ⟨f0, h0⟩ := ih.2
    obtain ⟨⟨u, salt, S, eb⟩, h2⟩ := commit_ok hS h0 e
    obtain ⟨-, -, -, -, f', h3, h4⟩ := h2 u salt S eb
    refine ⟨?_, f', h4⟩
    have l : m.length = (bytes m.val).length := by simp
    rw [List.length_drop, l, h3, commitBytes, List.length_append, show (B.bytes (uOf (seenBy O a) g a.toShare f')).length = 64 from List.length_ofFn]
    omega
/-- What a Reveal that passes gives, on the coordinator's request. -/
theorem reveal_ok (sound : ∀ k c m r s, φ.sign k c m r = some s → φ.verify (φ.pub k) c m s) {q k u} {c : Asked ℓ} {id s e e' w m}
    (hq : R.request g a q k (.reveal u c.pick c.cms c.sealed c.ctx c.M)) (h : open.Signer.open_reveal x q id s e e' = ok (.Ok (w, m))) :
    R.revealed g a w k (cont (seenBy O a) g k.S c) ∧ ∃ sig, φ.verify (φ.pub a.ks) (ascii "rime/open-65/session")
      (signed g.gid (a.i.val + 1) (cont (seenBy O a) g k.S c).ct) sig ∧
      bytes m.val = revealBytes ((vals (seenBy O a) g a.toShare k).sd, nsOf (seenBy O a) g a.toShare k c.pick, sig) := by
  have h := at_ok (hS.reveal q k _ _ _ _ _ _ id s e e' hq) h
  split_ifs at h
  swap; · exact (not_refuses h).elim
  obtain ⟨rep, h1, h2, cn, h3, h4⟩ := matches_ok h
  rcases Rime.OpenForm.Blame.step_reveal (can_step (O := O) (g := g) (a := a) () (.reveal u c.pick c.cms c.sealed c.ctx c.M) (ofToken k none)) with
    d | ⟨k', e1, -, d | ⟨rnd, sig, n, sg, d⟩⟩
  · rw [d] at h1; cases h1
  · rw [d] at h1; cases h1
  · cases e1
    rw [d] at h1 h3; cases h1; cases h3
    exact ⟨h4, sig, sound _ _ _ _ _ sg, h2⟩
omit hS in
theorem sign_step {k cn u sd sig rep} (h : (step O g a () (.sign u sd sig) (ofToken k (some cn))).1 = some rep) :
    sumTest (placeOf ℓ a.i k.S.1) (answersOf (seenBy O a) g a.toShare k cn sd) ∧ rep = fun m => (outsOf (seenBy O a) g a.toShare k cn sd m).1 := by
  rcases Rime.OpenForm.Blame.step_sign (can_step (O := O) (g := g) (a := a) () (.sign u sd sig) (ofToken k (some cn))) with
    d | ⟨k', c', e1, -, -, -, d | ⟨d1, d⟩⟩
  · rw [d] at h; cases h
  · rw [d] at h; cases h
  · cases e1; rw [d] at h; cases h; exact ⟨d1, rfl⟩
end

variable (O g a R) in
/-- What the record and the signer's state have in common while a reply is on its way. -/
def Waits (t : Record φ κ) (k : Token ℓ (φ.world κ)) : Owes → Prop :=
  let see := seenBy O a; let p := keptOf see g a.toShare k; let drawn := ∀ j, ((vals see g a.toShare k).nonce j).isSome
  let shown (c : Asked ℓ) (m : Bytes) := ∃ sig, φ.verify (φ.pub a.ks) (ascii "rime/open-65/session")
    (signed g.gid (a.i.val + 1) (cont see g t.S c).ct) sig ∧ m = revealBytes ((vals see g a.toShare k).sd, nsOf see g a.toShare k c.pick, sig)
  let signs (c : Asked ℓ) (sd : Fin ℓ.n → Seed) (m : Bytes) := sumTest (placeOf ℓ a.i t.S.1) (answersOf see g a.toShare k (cont see g t.S c) sd) ∧
    m = signBytes fun n => (outsOf see g a.toShare k (cont see g t.S c) sd n).1
  fun
  | .commit c m => t.step = 0 ∧ R.committed g a c k ∧ drawn ∧ ∃ u, m = commitBytes (p.1, p.2.1, p.2.2, u)
  | .idle c => t.step = 1 ∧ R.committed g a c k ∧ drawn
  | .reveal w m => t.step = 2 ∧ drawn ∧ ∃ c ∈ (t.batch a.i).asked, R.revealed g a w k (cont see g t.S c) ∧ shown c m
  | .both own m m' => t.step = 2 ∧ drawn ∧ ∃ c ∈ (t.batch a.i).asked, shown c m ∧
      signs c (fun j => if j = a.i then (vals see g a.toShare k).sd else fix 48 own) m'
  | .sign m => t.step = 3 ∧ ∃ c ∈ (t.batch a.i).asked, signs c (fun j => ((t.batch j).sd).getD 0) m
variable (hS : Signs O R x g a) (hJ : Judges O g J y) (sound : ∀ k c m r s, φ.sign k c m r = some s → φ.verify (φ.pub k) c m s)
  (listed : g.vs a.i = some (φ.pub a.ks))
include hJ in
theorem begins {hds z req} (h : Begins y S hds (.Ok (z, req))) : ∃ b : Fin ℓ.n → Batch ℓ (φ.world κ), (∀ j, (b j).S = S) ∧
    Each req.val (listOf S.1) (fun j => commitRequestBytes (b j).u (b j).salt S) ∧ J z ⟨0, S, b, ∅, fun _ _ => .idle⟩ := by
  obtain ⟨s, salts, h1, h2, e⟩ := h
  have h := (at_ok (hJ.begin s hds salts h2) e).2 S h1
  by_cases c : hds.length ≠ ℓ.t ∨ salts.length ≠ ℓ.t
  · rw [if_pos c] at h; exact (not_refuses h).elim
  rw [if_neg c] at h
  dsimp only at h
  generalize List.find? _ _ = o at h
  cases o with
  | none =>
    rw [Option.elim_none] at h
    split_ifs at h
    · exact (not_refuses h).elim
    have := gives_ok h
    exact ⟨fun j => ⟨fix 64 (entry hds.val (listOf S.1) j), (salts.val.map key).getD ((listOf S.1).idxOf j) 0, S, none, none, none⟩,
      fun _ => Eq.refl S, this⟩
  | some j => exact (not_refuses h).elim
include hJ in
theorem asks {t z z' b i} (hz : J z t) (hi : i ∈ t.S.1) (h : Asks y i t.S z z' b) : t.step = 1 ∧ ∃ c : Asked ℓ,
    IsAsk t.S (bytes b.val) (.reveal (t.batch i).u c.pick c.cms c.sealed c.ctx c.M) ∧
      J z' { t with step := 2, batch := fun j => { t.batch j with asked := some c } } := by
  obtain ⟨ctx, msg, aud, req, h1, e, eb⟩ := h
  have h := at_ok (P := fun r => _) (hJ.reveal z t ctx msg aud hz h1) e
  change (if _ then _ else _) at h
  split_ifs at h with c
  · exact (not_refuses h.1).elim
  · have q := gives_ok h.1
    refine ⟨by omega, _, ⟨?_, eb.trans (each_slot q hi)⟩, h.2⟩
    show (bytes ctx.val).length < 256
    have : ctx.length = (bytes ctx.val).length := by simp
    omega
theorem still {t : Record φ κ} {k v} {r : Res α} {x' kind next} {P : Record φ κ → Prop} (h : AtStep O g t J k v r x' kind next)
    (p0 : P t) (p1 : P (t.heard v).ended)
    (nx : (∀ i ∈ t.S.1, ∃ w, kind w ∧ valueBytes w = entry v.val (listOf t.S.1) i ∧ Judged O g t i (t.request i) w) → next → ∃ t, J x' t ∧ P t) :
    ∃ t, J x' t ∧ P t := by
  unfold AtStep at h
  split_ifs at h
  · exact ⟨_, h.2, p0⟩
  · cases hv : (t.heard v).verdict fun i => t.Fails O g kind i (entry v.val (listOf t.S.1) i) with
    | none => rw [hv] at h; exact nx (fun i hi => decodes O g (verdict_none (t.heard v) hv i hi)) h
    | some w => rw [hv] at h; exact ⟨_, h.2, p1⟩
theorem unmoved {t : Record φ κ} {k v x' kind next} (h : AtStep O g t J k v (.Err .Refused : Res α) x' kind next)
    (nx : (∀ i ∈ t.S.1, ∃ w, kind w ∧ valueBytes w = entry v.val (listOf t.S.1) i ∧ Judged O g t i (t.request i) w) → ¬ next) : J x' t := by
  unfold AtStep at h
  split_ifs at h
  · exact h.2
  · cases hv : (t.heard v).verdict fun i => t.Fails O g kind i (entry v.val (listOf t.S.1) i) with
    | none => rw [hv] at h; exact (nx (fun i hi => decodes O g (verdict_none (t.heard v) hv i hi)) h).elim
    | some w =>
      rw [hv] at h
      obtain ⟨⟨_, ⟨⟩, rfl⟩, -⟩ := h
      unfold Record.verdict at hv
      generalize List.find? _ _ = o at hv
      cases o with
      | none => change (if (t.heard v).quiet = ∅ then none else some Why.nobody) = _ at hv; split at hv <;> cases hv
      | some i => cases hv
theorem any_values {γ : Type} {t : Record φ κ} {v : Slice (alloc.vec.Vec U8)} {kind : Value ℓ (φ.world κ) → Prop} (mk : γ → Value ℓ (φ.world κ))
    (hk : ∀ w, kind w → ∃ c, w = mk c) (h : ∀ i ∈ t.S.1, ∃ w, kind w ∧ valueBytes w = entry v.val (listOf t.S.1) i ∧ Judged O g t i (t.request i) w)
    (other : γ) : ∃ c : Fin ℓ.n → γ, t.Took O g v fun i => mk (c i) := by
  have (i : Fin ℓ.n) : ∃ c, i ∈ t.S.1 → valueBytes (mk c) = entry v.val (listOf t.S.1) i ∧ Judged O g t i (t.request i) (mk c) := by
    by_cases hi : i ∈ t.S.1
    · obtain ⟨w, a1, a2⟩ := h i hi; obtain ⟨c, rfl⟩ := hk w a1; exact ⟨c, fun _ => a2⟩
    · exact ⟨other, fun n => (hi n).elim⟩
  choose c hc using this
  exact ⟨c, hc⟩
include hJ in
theorem declines {t z z'} (h : J z t) (e : Declines y z z') : J z' t := by
  rcases e with ⟨v, e | e | e⟩ | ⟨ctx, msg, aud, hm, e⟩
  · refine unmoved (at_ok (P := fun r => _) (hJ.committed z t v h) e) fun all nx => ?_
    obtain ⟨c, hc⟩ := any_values (fun c => .commit c) is_commit all (0, 0, fun _ => (0, 0), 0)
    obtain ⟨⟨_, ⟨⟩, -⟩, -⟩ := nx c hc
  · refine unmoved (at_ok (P := fun r => _) (hJ.revealed z t v h) e) fun all nx => ?_
    obtain ⟨c, hc⟩ := any_values (fun c => .reveal c) is_reveal all (0, [], 0)
    have := nx c hc
    dsimp only at this
    split_ifs at this <;> obtain ⟨⟨_, ⟨⟩, n⟩, -⟩ := this
    cases n
  · refine unmoved (at_ok (P := fun r => _) (hJ.signed z t v h) e) fun all nx => ?_
    obtain ⟨c, hc⟩ := any_values (fun c => .sign c) is_sign all fun _ => .idle
    obtain ⟨⟨_, ⟨⟩, -⟩, -⟩ := nx c hc
  · have h := at_ok (P := fun r => _) (hJ.reveal z t ctx msg aud h hm) e
    change (if _ then _ else _) at h
    split_ifs at h
    · exact h.2
    · obtain ⟨⟨_, ⟨⟩, -⟩, -⟩ := h
include hS hJ sound in
/-- The answer to a request for two signers. -/
theorem answers {t k z z' c own out} (h1 : J z t) (h3 : Honest O g t a k a.i) (hw : Waits O g a R t k (.idle c))
    (h : Answers x y a.i t.S z z' c own out) : ∃ t', J z' t' ∧ t'.S = t.S ∧ Honest O g t' a k a.i ∧ 4867 ≤ (bytes out.val).length ∧
      Waits O g a R t' k (.both (bytes own.val) ((bytes out.val).take 4867) ((bytes out.val).drop 4867)) := by
  let _ : Form := { mode := .plain }
  obtain ⟨s1, h4, h5⟩ := hw
  obtain ⟨b, l, b', q, other, id, s, e, e', ha, hb, e1, e2, e3⟩ := h
  obtain ⟨-, cq, a1, a2⟩ := asks hJ h1 h3.mem ha
  have p := at_ok (hJ.pair z' _ l b own a2 hb) e1
  split_ifs at p with n nq <;> try exact (not_refuses p).elim
  obtain ⟨j, hj, ej⟩ : ∃ j ∈ t.S.1, l.val = j.val + 1 := by by_contra m; push_neg at m; exact n (.inr (.inr m))
  have p := p j hj ej
  split_ifs at p with fl
  · exact (not_refuses p).elim
  have eb := gives_ok p
  obtain ⟨w, k1, k2, k3⟩ := decodes O g fl
  obtain ⟨⟨sd, ns, sg⟩, rfl⟩ := is_reveal w k1
  have lo : own.val.length = 4867 := by have := four_seeds k3; rw [show revealBytes _ = _ from k2] at this; simpa using this
  have lb : b'.deref.length - 4675 = (bytes b.val).length := by simp [Slice.length, eb, lo]
  have by' : bytes b'.deref.val = bytes b.val ++ bytes (own.val.take 48 ++ own.val.drop 240) := by simp [eb]
  have r := at_ok (hS.readPair c k b'.deref h4) e2
  split_ifs at r
  · exact (not_refuses r).elim
  rw [lb, by', List.take_left, List.drop_left] at r
  have r := r.2 _ _ _ _ _ _ (h3.set ▸ a1)
  split_ifs at r <;> try exact (not_refuses r).elim
  obtain ⟨r1, r2⟩ := gives_ok r
  have u := at_ok (hS.signPair q k _ _ _ _ _ _ id s e e' other.deref r1) e3
  simp only [if_neg fun c : ℓ.t ≠ 2 => n (.inl c)] at u
  split_ifs at u <;> try exact (not_refuses u).elim
  rcases Rime.OpenForm.Blame.step_reveal (can_step (O := O) (g := g) (a := a) ()
    (.reveal (t.batch a.i).u cq.pick cq.cms cq.sealed cq.ctx cq.M) (ofToken k none)) with d | ⟨k', d1, -, d | ⟨rnd, sig, nn, sg', d⟩⟩ <;>
    rw [d] at u <;> try exact (not_refuses u).elim
  cases d1
  obtain ⟨cn, -, u⟩ := u
  obtain ⟨rep, u1, u2⟩ := matches_ok u
  obtain ⟨u3, rfl⟩ := sign_step (cn := cont (seenBy O a) g k.S cq) u1
  have vf := sound _ _ _ _ _ sg'
  have hn := h3.asked s1 cq
  have len := four_seeds (judged_reveal hn rfl (c := cq) rfl h5 (sig := sig) (h3.set ▸ vf))
  have fx : fixed 48 other.deref.val = fix 48 (bytes own.val) := by
    rw [fixed, deref_val, r2, bytes_append, fix_append_left _ _ (by simp [lo]), bytes_take, fix_of_take _ le_rfl]
  rw [fx] at u2 u3
  refine ⟨_, a2, rfl, hn, by rw [u2, List.length_append]; omega, rfl, h5, cq, rfl, ⟨sig, h3.set ▸ vf, ?_⟩, h3.set ▸ u3, ?_⟩
  · rw [u2, ← len, List.take_left]
  · rw [u2, ← len, List.drop_left, ← h3.set]
include hS hJ sound listed in
theorem seated {z w} (h : Seated x y a.i S z w) : ∃ t k, J z t ∧ t.S = S ∧ Honest O g t a k a.i ∧ Waits O g a R t k w := by
  induction h with
  | @begin o h hds z req b f c o' m ho hb eb e =>
    obtain ⟨f0, h0⟩ := (offered hS ho).2
    obtain ⟨bt, b1, b2, b3⟩ := begins hJ hb
    obtain ⟨⟨u, salt, S', e'⟩, h2⟩ := commit_ok hS h0 e
    have hi : a.i ∈ S.1 := by
      by_contra n; rw [each_out b2 n, e'] at eb; simp [commitRequestBytes, le16] at eb
    obtain ⟨c1, -, c2, c3, f', c4, -⟩ := h2 _ _ _ (eb.trans (each_slot b2 hi))
    exact ⟨_, ⟨f0, _, (bt a.i).salt, S⟩, b3, rfl, ⟨rfl, hi, rfl, ⟨c1, rfl, b1 _, rfl⟩, nofun, nofun, listed⟩, rfl, c3, c2, _, c4⟩
  | @silent z w q z' _ e ih =>
    obtain ⟨t, k, h1, h2, h3, h4⟩ := ih
    exact ⟨_, k, at_ok (hJ.silent z t q h1) e, h2, h3.silent _, by cases w <;> exact h4⟩
  | refused _ e ih => obtain ⟨t, k, h1, h2⟩ := ih; exact ⟨t, k, declines hJ h1 e, h2⟩
  | @committed z c m v out z' _ ev e ih =>
    obtain ⟨t, k, h1, rfl, h3, s0, h4, h5, u, rfl⟩ := ih
    obtain ⟨nx, all⟩ := took (at_ok (P := fun r => _) (hJ.committed z t v h1) e)
    obtain ⟨cs, c1, c2, -⟩ := pick_values (fun c => .commit c) is_commit all a.i (_, _, _, u) (0, 0, fun _ => (0, 0), 0)
      fun _ => ⟨ev.symm, judged_commit h3 s0 u⟩
    exact ⟨_, k, (nx cs c1).2, rfl, h3.committed cs (by rw [c2]; exact ⟨rfl, rfl, rfl⟩), rfl, h4, h5⟩
  | @reveal z c z' b q id s e e' w m _ ha er ev ih =>
    obtain ⟨t, k, h1, rfl, h3, s1, h4, h5⟩ := ih
    obtain ⟨-, cq, a1, a2⟩ := asks hJ h1 h3.mem ha
    have h6 := (at_ok (hS.read c k b h4) er).2 _ _ _ _ _ _ (h3.set ▸ a1)
    split_ifs at h6 <;> try exact (not_refuses h6).elim
    have h7 := gives_ok h6
    obtain ⟨r1, r2⟩ := reveal_ok hS sound h7 ev
    exact ⟨_, k, a2, rfl, h3.asked s1 cq, rfl, h5, cq, rfl, h3.set ▸ r1, h3.set ▸ r2⟩
  | @revealed z w m v req z' b m' _ ev e eb es ih =>
    obtain ⟨t, k, h1, rfl, h3, s2, h5, c, hc, h6, sig, h7, rfl⟩ := ih
    obtain ⟨nx, all⟩ := took (at_ok (P := fun r => _) (hJ.revealed z t v h1) e)
    obtain ⟨zs, c1, c2, -⟩ := pick_values (fun c => .reveal c) is_reveal all a.i (_, _, sig) (0, [], 0)
      fun _ => ⟨ev.symm, judged_reveal h3 s2 hc h5 h7⟩
    have h8 := nx zs c1
    dsimp only at h8
    split_ifs at h8 <;> try exact (not_refuses h8.1).elim
    have q := gives_ok h8.1
    have q := eb.trans (each_slot q h3.mem)
    rw [← h3.set] at q
    have h9 := (at_ok (hS.sign w k _ b h6) es).2 _ _ _ q
    split_ifs at h9 <;> try exact (not_refuses h9).elim
    obtain ⟨rep, r1, r2⟩ := matches_ok h9
    obtain ⟨r3, rfl⟩ := sign_step r1
    exact ⟨_, k, h8.2, rfl, h3.revealed s2 zs (by rw [c2]), rfl, c, hc, h3.set ▸ r3, r2⟩
  | @pair z c z' own out j m m' _ ha es ih =>
    obtain ⟨t, k, h1, rfl, h3, hw⟩ := ih
    obtain ⟨t', a1, a2, a3, -, a4⟩ := answers hS hJ sound h1 h3 hw ha
    have p := at_ok (hJ.split j out.deref) es
    split_ifs at p
    · exact (not_refuses p).elim
    obtain ⟨p1, p2⟩ := gives_ok p
    exact ⟨t', k, a1, a2, a3, by rw [p1, p2, deref_val, bytes_take, bytes_drop]; exact a4⟩
  | @paired z own m m' v req z' _ ev eo e ih =>
    obtain ⟨t, k, h1, rfl, h3, s2, h5, c, hc, ⟨sig, h7, rfl⟩, h8⟩ := ih
    obtain ⟨nx, all⟩ := took (at_ok (P := fun r => _) (hJ.revealed z t v h1) e)
    obtain ⟨zs, c1, c2, c3⟩ := pick_values (fun c => .reveal c) is_reveal all a.i (_, _, sig) (fix 48 own, [], 0)
      fun _ => ⟨ev.symm, judged_reveal h3 s2 hc h5 h7⟩
    have h9 := nx zs c1
    dsimp only at h9
    split_ifs at h9 <;> try exact (not_refuses h9.1).elim
    let _ : Form := { mode := .plain }
    have sds : (fun j => if j = a.i then (vals (seenBy O a) g a.toShare k).sd else fix 48 own) = fun j => (zs j).1 := funext fun j => by
      split_ifs with n
      · rw [n, c2]
      by_cases hj : j ∈ t.S.1
      · rw [← fix_of_take own le_rfl, ← eo j hj n, fix_of_take _ le_rfl, slot, ← (c1 j hj).1, valueBytes, revealBytes, List.append_assoc, fix_append]
      · rw [c3 j hj n]
    exact ⟨_, k, h9.2, rfl, h3.revealed s2 zs (by rw [c2]), rfl, c, hc, sds ▸ h8⟩
include hJ in
theorem begun {i z f} (h : Begun y i S z f) : ∃ t, J z t ∧ t.S = S ∧ (f = true → i ∈ t.S.1 → i ∈ t.quiet) := by
  induction h with
  | begin h => obtain ⟨_, -, -, h⟩ := begins hJ h; exact ⟨_, h, rfl, nofun⟩
  | @silent z f q z' _ e ih =>
    obtain ⟨t, h, s, p⟩ := ih
    refine ⟨_, at_ok (hJ.silent z t q h) e, s, fun c n => ?_⟩
    rcases Bool.or_eq_true_iff.1 c with c | c
    · exact Finset.mem_union_left _ (p c n)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨n, c⟩)
  | @committed z f v r z' _ e ih =>
    obtain ⟨t, h, p⟩ := ih
    exact still (at_ok (P := fun r => _) (hJ.committed z t v h) e) p ⟨p.1, fun c n => Finset.mem_union_left _ (p.2 c n)⟩ fun all nx =>
      have ⟨c, hc⟩ := any_values (fun c => .commit c) is_commit all (0, 0, fun _ => (0, 0), 0); ⟨_, (nx c hc).2, p⟩
  | @reveal z f ctx msg aud r z' _ hm e ih =>
    obtain ⟨t, h, p⟩ := ih
    have h := at_ok (P := fun r => _) (hJ.reveal z t ctx msg aud h hm) e
    change (if _ then _ else _) at h
    split_ifs at h <;> exact ⟨_, h.2, p⟩
  | @revealed z f v r z' _ e ih =>
    obtain ⟨t, h, p⟩ := ih
    refine still (at_ok (P := fun r => _) (hJ.revealed z t v h) e) p ⟨p.1, fun c n => Finset.mem_union_left _ (p.2 c n)⟩ fun all nx => ?_
    obtain ⟨c, hc⟩ := any_values (fun c => .reveal c) is_reveal all (0, [], 0)
    have := nx c hc
    dsimp only at this
    split_ifs at this <;> exact ⟨_, this.2, p⟩
  | @signed z f v r z' _ e ih =>
    obtain ⟨t, h, p⟩ := ih
    exact still (at_ok (P := fun r => _) (hJ.signed z t v h) e) p ⟨p.1, fun c n => Finset.mem_union_left _ (p.2 c n)⟩ fun all nx =>
      have ⟨c, hc⟩ := any_values (fun c => .sign c) is_sign all fun _ => .idle; ⟨_, (nx c hc).2, p⟩
/-- A verdict names no signer that was named silent, and nobody outside the set. -/
theorem quiet_spared {t : Record φ κ} {k v} {r : Res α} {x' kind next} (h : AtStep O g t J k v r x' kind next) {j : Fin ℓ.n}
    (hj : j ∈ t.S.1 → j ∈ (t.heard v).quiet) (nx : (∀ i ∈ t.S.1, ∃ w, kind w ∧ valueBytes w = entry v.val (listOf t.S.1) i ∧
      Judged O g t i (t.request i) w) → next → Spared r j) : Spared r j := by
  unfold AtStep at h
  split_ifs at h
  · exact fun h' => nomatch refuses_unique h.1 h'
  · cases hv : (t.heard v).verdict fun i => t.Fails O g kind i (entry v.val (listOf t.S.1) i) with
    | none => rw [hv] at h; exact nx (fun i hi => decodes O g (verdict_none (t.heard v) hv i hi)) h
    | some w =>
      rw [hv] at h
      intro h'
      obtain rfl := refuses_unique h.1 h'
      unfold Record.verdict at hv
      generalize hf : List.find? _ _ = o at hv
      cases o with
      | none => change (if (t.heard v).quiet = ∅ then none else some Why.nobody) = _ at hv; split at hv <;> cases hv
      | some i =>
        change some (Why.party (i.val + 1)) = _ at hv
        obtain rfl : i = j := Fin.ext (by simpa using hv)
        have h1 := List.find?_some hf
        have h2 := List.mem_of_find?_eq_some hf
        simp only [decide_eq_true_eq] at h1
        exact h1.1 (hj (show i ∈ (t.heard v).S.1 by simpa [listOf] using h2))
omit [rime.Ext] in
theorem begin_spared {r : Res α} {c e : Prop} {_ : Decidable c} {_ : Decidable e} {l : List (Fin ℓ.n)} {F : Fin ℓ.n → Prop} {_ : DecidablePred F} {P j}
    (h : if c then Refuses r .refused else (l.find? fun j => decide (F j)).elim (if e then Refuses r .nobody else Gives r P)
      fun j => Refuses r (.party (j.val + 1))) (n : Refuses r (.party (j.val + 1))) (ok : ¬ F j) : False := by
  by_cases a : c
  · rw [if_pos a] at h; exact nomatch refuses_unique h n
  rw [if_neg a] at h
  generalize hf : List.find? _ _ = p at h
  cases p with
  | none =>
    rw [Option.elim_none] at h
    split_ifs at h
    · cases refuses_unique h n
    · exact gives_spared h _ n
  | some i =>
    obtain rfl : i = j := Fin.ext (by simpa using refuses_unique h n)
    exact ok (of_decide_eq_true (List.find?_some (p := fun j => decide (F j)) hf))
include hJ in
theorem passed_over {t z v j} (h1 : J z t) (hj : j ∈ t.S.1 → j ∈ (t.heard v).quiet) : OpenSession.committed z y v ⦃ r _ => Spared r j ⦄ ∧
    OpenSession.revealed z y v ⦃ r _ => Spared r j ⦄ ∧ OpenSession.signed z y v ⦃ r _ => Spared r j ⦄ := by
  refine ⟨spec_mono (hJ.committed _ _ v h1) fun ⟨r, x'⟩ h => quiet_spared (J := J) (x' := x') h hj fun all nx => ?_,
    spec_mono (hJ.revealed _ _ v h1) fun ⟨r, x'⟩ h => quiet_spared (J := J) (x' := x') h hj fun all nx => ?_,
    spec_mono (hJ.signed _ _ v h1) fun ⟨r, x'⟩ h => quiet_spared (J := J) (x' := x') h hj fun all nx => ?_⟩
  · obtain ⟨c, hc⟩ := any_values (fun c => .commit c) is_commit all (0, 0, fun _ => (0, 0), 0); exact gives_spared (nx c hc).1 _
  · obtain ⟨c, hc⟩ := any_values (fun c => .reveal c) is_reveal all (0, [], 0)
    have := nx c hc
    dsimp only at this
    split_ifs at this <;> first | exact gives_spared this.1 _ | exact fun n => nomatch refuses_unique this.1 n
  · obtain ⟨c, hc⟩ := any_values (fun c => .sign c) is_sign all fun _ => .idle; exact gives_spared (nx c hc).1 _
include hS hJ sound listed in
theorem fair : Fair x y a.i S where
  begin o h hds r ho eh := by
    rintro ⟨s, salts, h1, h2, e⟩ n
    have h := (at_ok (hJ.begin s hds salts h2) e).2 S h1
    exact begin_spared h n fun c => c.1 ((congrArg List.length eh).trans (offered hS ho).1)
  committed z c m v h ev := by
    obtain ⟨t, k, h1, rfl, h3, s0, -, -, u, rfl⟩ := seated hS hJ sound listed h
    exact (no_frame O g y hJ z t v a k _ h1 h3).1 s0 u ev
  revealed z w m v h ev := by
    obtain ⟨t, k, h1, rfl, h3, s2, h5, c, hc, -, sig, h7, rfl⟩ := seated hS hJ sound listed h
    exact (no_frame O g y hJ z t v a k _ h1 h3).2.1 s2 c hc h5 sig h7 ev
  paired z own m m' v h ev := by
    obtain ⟨t, k, h1, rfl, h3, s2, h5, c, hc, ⟨sig, h7, rfl⟩, -⟩ := seated hS hJ sound listed h
    exact (no_frame O g y hJ z t v a k _ h1 h3).2.1 s2 c hc h5 sig h7 ev
  beside z w m l b own h eo hb el := by
    obtain ⟨t, k, h1, rfl, h3, s2, h5, c, hc, -, sig, h7, rfl⟩ := seated hS hJ sound listed h
    refine spec_mono (hJ.pair z t l b own h1 hb) fun r p n => ?_
    split_ifs at p <;> try exact nomatch refuses_unique p n
    have p := p a.i h3.mem el
    rw [if_neg (eo ▸ (spares O g t a k a.i h3).2.1 s2 c hc h5 sig h7)] at p
    exact gives_spared p _ n
  split z c z' own out j h ha := by
    obtain ⟨t, k, h1, rfl, h3, hw⟩ := seated hS hJ sound listed h
    obtain ⟨-, -, -, -, a, -⟩ := answers hS hJ sound h1 h3 hw ha
    refine spec_mono (hJ.split j out.deref) fun r p => ?_
    rw [if_neg (by simp [Slice.length] at a ⊢; omega)] at p
    exact gives_spared p _
  signed z m v h ev := by
    obtain ⟨t, k, h1, rfl, h3, s3, c, hc, h4, rfl⟩ := seated hS hJ sound listed h
    exact (no_frame O g y hJ z t v a k _ h1 h3).2.2 s3 c hc h4 ev
  silent z v h := by
    obtain ⟨t, h1, -, hj⟩ := begun hJ h
    replace hj := hj rfl
    obtain ⟨p1, p2, p3⟩ := passed_over hJ (v := v) h1 fun n => Finset.mem_union_left _ (hj n)
    refine ⟨p1, p2, p3, fun l b own hb => spec_mono (hJ.pair z t l b own h1 hb) fun r p n => ?_⟩
    · split_ifs at p with c q <;> try exact nomatch refuses_unique p n
      obtain ⟨j, hm, ej⟩ : ∃ j ∈ t.S.1, l.val = j.val + 1 := by by_contra m; push_neg at m; exact c (.inr (.inr m))
      have p := p j hm ej
      split_ifs at p
      · obtain rfl : j = a.i := Fin.ext (by have := refuses_unique p n; simp at this; omega)
        have e : t.quiet = ∅ := not_not.1 (not_or.1 q).1
        exact absurd (hj hm) (by rw [e]; exact Finset.notMem_empty _)
      · exact gives_spared p _ n
  empty := by
    refine ⟨?_, fun z f v h e => ?_, fun l b e => ⟨spec_mono (hJ.split l b) fun r p => ?_, fun z f q h hq => ?_⟩⟩
    · rintro hds r eh ⟨s, salts, h1, h2, e⟩ n
      exact begin_spared ((at_ok (hJ.begin s hds salts h2) e).2 S h1) n fun c => c.2 eh
    · obtain ⟨t, h1, rfl, -⟩ := begun hJ h
      exact passed_over hJ h1 fun n => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨n, e⟩)
    · rw [if_neg (by simp [e])] at p
      exact gives_spared p _
    · obtain ⟨t, h1, -⟩ := begun hJ h
      refine spec_mono (hJ.pair z t l q b h1 hq) fun r p n => ?_
      by_cases c : ℓ.t ≠ 2 ∨ t.step ≠ 2 ∨ ∀ j ∈ t.S.1, l.val ≠ j.val + 1
      · rw [if_pos c] at p; cases refuses_unique p n
      · rw [if_neg c, if_pos (.inr e)] at p; cases refuses_unique p n
  others l b own hl := by
    refine ⟨spec_mono (hJ.split l b) fun r p n => ?_, fun z f h hb => ?_⟩
    · split_ifs at p
      exacts [hl (by simpa using refuses_unique p n), gives_spared p _ n]
    obtain ⟨t, h1, -⟩ := begun hJ h
    refine spec_mono (hJ.pair z t l b own h1 hb) fun r p n => ?_
    split_ifs at p with c <;> try exact nomatch refuses_unique p n
    obtain ⟨j, hj, ej⟩ : ∃ j ∈ t.S.1, l.val = j.val + 1 := by by_contra m; push_neg at m; exact c (.inr (.inr m))
    have p := p j hj ej
    split_ifs at p
    exacts [hl (by simpa using refuses_unique p n), gives_spared p _ n]
omit [rime.Ext] in
theorem recover_parts {p : Description (G φ κ)} {b seed i r z} (hr : IsRecord p b r) (h : run O () (Rime.recover (T := T φ κ) p seed i r) = some z) :
    run O () (Rime.check (T := T φ κ) p r) = some z.1 ∧ z.1.vs z.2.i = some (φ.pub z.2.ks) := by
  let _ : Form := { mode := .plain }
  simp only [Rime.recover, run_bind, run_load, Option.bind_eq_some_iff, run_pure, Option.some.injEq, Option.ite_none_right_eq_some] at h
  obtain ⟨g, h1, _, -, a, ⟨l, rfl⟩, rfl⟩ := h
  refine ⟨h1, ?_⟩
  rw [OpenTie.run_check (h := hr), Option.ite_none_right_eq_some] at h1
  obtain ⟨-, ⟨⟩⟩ := h1
  exact l.2.1
omit [rime.Ext] in
theorem fairness : Fairness := by
  intro _ φ ℓ hℓ κ O hX sound p d hp hd s b b' r r' x y i j hr hr' ev ep e1 e2 e3 ej S
  let _ : Form := { mode := .plain }
  have K := (keys_relays hX hℓ hp d hd).1
  obtain ⟨-, -, a3⟩ := at_ok (K.recover s b) e1
  obtain ⟨i', hi⟩ : ∃ i', Lists O p i' (key s) := by
    by_contra n; push_neg at n; exact not_refuses ((a3 r hr).1 n)
  obtain ⟨⟨g, a⟩, z1, z2, -⟩ := matches_ok ((a3 r hr).2 i' hi)
  obtain ⟨c1, c2⟩ := recover_parts hr (Option.filter_eq_some_iff.1 z1).1
  have y2 : IsGroup O p y g := by
    rcases e2 with e2 | e2
    · obtain ⟨g', y1, y2⟩ := matches_ok ((at_ok (K.check b') e2).2.2 r' hr')
      rw [OpenTie.run_check (h := hr), Option.ite_none_right_eq_some] at c1
      rw [OpenTie.run_check (h := hr'), Option.ite_none_right_eq_some] at y1
      obtain ⟨-, ⟨⟩⟩ := y1
      have : g = groupOf O (gidAt O p r') r'.publicValues := (Option.some.inj c1.2).symm.trans (by rw [gidAt, gidAt, ev, ep])
      exact this ▸ y2
    · exact at_ok (K.holds x g a z2).1 e2
  obtain rfl : a.i = i := Fin.ext (by have := at_ok (K.holds x g a z2).2 e3; simp only [number] at this; omega)
  exact fair (signs hX (IsSigner.ready z2) (linksOf O) rfl rfl rfl rfl)
    (judges hX ⟨IsGroup.keyed y2, y2.pk, y2.set, y2.expanded⟩) sound c2
end Rime.Tie.OpenTie
