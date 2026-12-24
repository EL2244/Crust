import Refine.Rime.Witness.Whole
import Refine.Rime.Proof.Gated.Steps
/-! # Bound sessions: honest sessions on the translated code -/
noncomputable section
namespace Rime.Tie.Gated.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Finset
open Common hiding fixed
open Rime.Masked (Values)
open Tie.Witness Tie.Witness.Whole
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt
variable [Form]
set_option linter.unusedSectionVars false
omit [Form] in
theorem xor_twice {n : ℕ} (x y : B n) : xor (xor x y) y = x := funext fun i => Fin.ext (by simp [Rime.xor])
omit [Form] in
theorem drop_const (c : Fin 256) : B.drop 32 48 (fun _ : Fin 80 => c) = fun _ => c := funext fun i => dif_pos (by have := i.isLt; omega)
theorem tail_const (x : Seed) (a m : ℕ) (h : 48 ≤ a ∧ a + m ≤ 128) : fix m ((x.bytes ++ List.replicate 80 255).drop a) = fun _ => 255 := funext fun i => by
  have := i.isLt
  show (List.drop a _).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right (by rw [length_B]; omega), List.getElem?_replicate,
    if_pos (by rw [length_B]; omega)]; rfl
omit [Form] in
theorem fold_twice {ι : Type} (f : ι → Seed) (l : List ι) (x : Seed) : l.foldr (fun j s => xor s (f j)) (l.foldr (fun j s => xor s (f j)) x) = x := by
  have out (l : List ι) (x y : Seed) : l.foldr (fun j s => xor s (f j)) (xor x y) = xor (l.foldr (fun j s => xor s (f j)) x) y := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.foldr_cons, List.foldr_cons, ih]; funext i; exact Fin.ext (by simp [Rime.xor, Nat.xor_assoc, Nat.xor_comm (y i).val])
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, List.foldr_cons, out, ih, xor_twice]
omit [Form] in
theorem fold_one {ι : Type} (f : ι → Seed) (m : ι) (h : ∀ k ≠ m, f k = 0) (x : Seed) : ∀ l : List ι, l.Nodup →
    l.foldr (fun j s => xor s (f j)) x = if m ∈ l then xor x (f m) else x
  | [], _ => by simp
  | k :: l, nd => by
    rw [List.foldr_cons, fold_one f m h x l nd.of_cons]
    by_cases e : k = m
    · subst e; rw [if_neg (List.nodup_cons.1 nd).1, if_pos (List.mem_cons_self ..)]
    · rw [h k e, show ∀ y : Seed, xor y 0 = y from fun y => funext fun i => Fin.ext (by simp [Rime.xor])]
      exact if_congr (by simp [Ne.symm e]) rfl rfl
section
variable [rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {R : Links φ κ} {x g a} (Sg : ∀ st, Signs O R x g a st)
include Sg
theorem commit_step {o hd S hds} (ho : R.offer g a o hd) (mem : a.i ∈ S.1) (own : hds a.i = hd) (q : Text) (salt : Key)
    (hq : bytes q.val = commitRequest hd salt S hds) (f) (n : ∀ k, ((stampedAt O a g hd salt S hds (seed f)).nonce k).isSome) :
    ∃ k o' c, session.Signer.commit x o q.deref f = ok (.Ok (k, o', c)) ∧ R.stamped g a k hd (stampedAt O a g hd salt S hds (seed f), S, hds) ∧
      bytes c.val = commitBytes ((stampedAt O a g hd salt S hds (seed f)).commit, paddedAt g (stampedAt O a g hd salt S hds (seed f)),
        Tie.hs O (.handle (seed f))) := by
  let st : Store φ κ := ⟨fun _ => true, fun _ => none, fun _ => none⟩
  obtain ⟨r, e, -, h⟩ := spec_imp_exists ((Sg st).commit o hd q.deref f ho rfl)
  have h := h hd salt S hds (by rw [deref_val, hq])
  rw [if_neg (by simp [mem, own]), step_commit, if_pos ⟨rfl, mem, own⟩] at h
  dsimp only at h
  rw [if_pos n] at h
  obtain ⟨⟨k, o', m⟩, rfl, h1, -, v, hv, h2⟩ := h
  obtain rfl : _ = v := Option.some.inj ((Function.update_self hd _ st.committed).symm.trans hv)
  exact ⟨k, o', m, e, h2, h1⟩
omit Sg in
theorem on_reveal {α : Type} {r : Res α} {P hd v hds cms sum} {S : SignerSet (G φ κ)} (mem : a.i ∈ S.1) (own : cms a.i = Values.commit v)
    (h : OnReveal a hd (v, S, hds) (revealBytes hd S cms sum [] []) r P) : Gives r (P (.reveal hd S cms sum [] [])) := by
  have := h.2 hd S cms sum [] [] ⟨mem, by decide, rfl⟩
  rwa [if_neg (by simp), if_neg (not_not.2 own)] at this
theorem reveal_step {k hd v hds cms sum} {S : SignerSet (G φ κ)} (mem : a.i ∈ S.1) {n : U16} (named : n.val = setNo S.1)
    (hk : R.stamped g a k hd (v, S, hds)) (own : cms a.i = v.commit) (r : Text) (hr : bytes r.val = revealBytes hd S cms sum [] [])
    {nil : Slice U8} (hn : bytes nil.val = []) {id} (gy : dig id = g.gid) : let c := sessionOf O g S cms sum [] [] hds
    ∃ q z e, session.Signer.read_reveal x k r.deref = ok (.Ok q) ∧ session.Signer.reveal x q id n nil nil = ok (.Ok (z, e)) ∧
      bytes e.val = valueBytes a.i S (valueAt a S v.sd c.ssid) ∧ R.opened g a z hd (v, c) := by
  let st : Store φ κ := ⟨fun _ => true, fun _ => some (v, S, hds), fun _ => none⟩
  obtain ⟨r', e₁, h₁⟩ := spec_imp_exists ((Sg st).read k hd _ r.deref hk)
  rw [deref_val, hr] at h₁
  obtain ⟨q, rfl, hq⟩ := on_reveal mem own h₁
  obtain ⟨r', e₂, h₂⟩ := spec_imp_exists ((Sg st).reveal q _ hd S cms sum [] [] id n nil nil hq rfl)
  rw [if_neg (not_not.2 ⟨gy, named, hn, hn⟩), step_reveal _ _ _ _ _ _ _ _ _ _ _ mem (by decide)] at h₂
  simp only [st, Option.elim_some, own, if_true] at h₂
  obtain ⟨w, h3, z, hz, ⟨y, m⟩, rfl, h4, hy⟩ := h₂
  obtain rfl : _ = z := Option.some.inj ((Function.update_self hd _ fun _ => none).symm.trans hz)
  obtain rfl : _ = w := Option.some.inj h3
  exact ⟨q, y, m, e₁, e₂, h4, hy⟩
omit Sg in
theorem on_sign {α : Type} {r : Res α} {P hd v c sd t z} (hz : signedAt O a g c v sd t = some z)
    (e : OnSign O g a ⟨fun _ => true, fun _ => none, fun _ => some (v, c)⟩ hd c (signRequest a.i hd c.S sd t) r P) : Gives r (P · z) := by
  have := e.2 hd sd t rfl
  rw [if_neg (not_not.2 rfl), step_sign] at this
  exact gives this hz
end
section
variable [rime.Ext] {ρ : Row} {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) {fresh : Key} {R : Links (fns ρ) (caps toy)} {y}
  (Co : Coordinates (oracles toy) R y (group toy fresh)) {x : Fin ρ.n → _} {s : Fin ρ.n → Held (G (fns ρ) (caps toy))}
  (Sg : ∀ j st, Signs (oracles toy) R (x j) (group toy fresh) (s j) st) (hi : ∀ j, (s j).i = j) (hz : ∀ j S, shareOf (s j).E (s j).i S = 0)
variable (S : SignerSet (G (fns ρ) (caps toy)))
include Co Sg hi in
theorem opens_of {P} (h : ∀ k t r n nil hd u, Drawn toy (group toy fresh) u →
    (∀ j, R.stamped (group toy fresh) (s (mem S j)) (k j) (hd (mem S j)) (u (mem S j), S, hd)) →
    R.desk (group toy fresh) t (desk toy S (group toy fresh) hd u) → n.val = setNo S.1 → bytes nil.val = [] →
    (∀ j, bytes (r j).val = revealBytes (hd (mem S j)) S (fun j => (u j).commit) (∑ j ∈ S.1, paddedAt (group toy fresh) (u j)) [] []) →
    P k t r n nil nil) : Opens y (x ∘ mem S) P := by
  let f := Array.repeat 48#usize 0#u8
  have small := few S toy.small
  have := fun j => spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => none⟩).offer f)
  choose z eo hd₀ _ hm ho using this
  obtain ⟨v₁, hv₁, l₁⟩ := slice_of small fun j => (z j).2
  obtain ⟨salts, hsalt, l₀⟩ := slice_of small fun _ : Fin ρ.t => arr 32#usize (0 : Key)
  have lt : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (show ρ.n ≤ 16 by have := toy.small; omega))
  obtain ⟨r, eb, -, hb⟩ := spec_imp_exists (Co.begin ⟨.ofNatLT _ lt⟩ v₁ salts)
  have hb := hb S rfl
  rw [if_neg (by simp [l₁, l₀])] at hb
  dsimp only at hb
  rw [none_named S fun j => by rw [hv₁, entry_mem, hm]; simp] at hb
  obtain ⟨⟨t₀, w₁⟩, rfl, hw₁, ht₀⟩ := hb
  generalize hh : (fun j => fix 64 (entry v₁.val (listOf S.1) j)) = hd at ht₀ hw₁
  simp only [show ∀ j, fix 64 (entry v₁.val (listOf S.1) j) = hd j from congrFun hh] at hw₁
  obtain rfl : hd₀ = fun j => hd (mem S j) := funext fun j => by rw [← hh, hv₁]; dsimp only; rw [entry_mem, hm, fix_B]
  obtain ⟨q, eq, hq⟩ := texts_of (f := fun j => commitRequest (hd (mem S j)) 0 S hd) (hw₁.trans (by
    rw [hsalt, list_mem]; exact List.ext_getElem (by simp) fun i _ _ => by simp [show key (arr 32#usize (0 : Key)) = 0 from fixed_arr 32#usize _]))
  have := fun j => commit_step (Sg (mem S j)) (ho j) (by rw [hi]; exact mem_mem S j) (by rw [hi]) (q j) 0 (hq j) f fun k => by
    show (gaussianSample _ _ _).isSome; erw [toy.nonce]; rfl
  choose k o' c ec hk hc using this
  have dr : Drawn toy (group toy fresh) fun j => stampedAt (oracles toy) (s j) (group toy fresh) (hd j) 0 S hd (seed f) :=
    ⟨fun j k => toy.nonce, fun j => by dsimp only; have := hi j; generalize s j = z at this ⊢; subst this; rfl⟩
  generalize hu : (fun j => stampedAt (oracles toy) (s j) (group toy fresh) (hd j) 0 S hd (seed f)) = u at dr
  simp only [show ∀ j, stampedAt (oracles toy) (s j) (group toy fresh) (hd j) 0 S hd (seed f) = u j from congrFun hu] at hk hc
  obtain ⟨v₂, hv₂, l₂⟩ := slice_of small c
  obtain ⟨⟨r, t₁⟩, e₂, h₂⟩ := spec_imp_exists (Co.committed t₀ _ v₂ ht₀)
  simp only [AtStage, uncurry', hv₂] at h₂
  rw [if_neg (by simp [l₂]), none_named S fun j c => c ⟨_, (entry_mem ..).trans (hc j)⟩] at h₂
  obtain ⟨⟨w₂, rfl, hw₂⟩, ht₁⟩ := h₂ (fun j => ((u j).commit, paddedAt (group toy fresh) (u j), Tie.hs (oracles toy) (.handle (seed f))))
    (onto S fun j => (entry_mem ..).trans (hc j))
  obtain ⟨h', eh, -⟩ := texts_mem S hw₂
  obtain ⟨nil, hn⟩ := some_slice [] (by decide)
  have ln : nil.length = 0 := by simpa using congrArg List.length hn
  obtain ⟨⟨r, t₂⟩, e₃, h₃⟩ := spec_imp_exists (Co.reveal t₁ _ nil nil ht₁ (by rw [Room, ln]; scalar_tac))
  simp only [uncurry', hn] at h₃
  rw [if_neg (by simp [ln])] at h₃
  obtain ⟨⟨w₃, rfl, hw₃⟩, ht₂⟩ := h₃
  obtain ⟨r, er, hr⟩ := texts_mem S hw₃
  exact ⟨f, _, salts, nil, nil, _, o', k, _, v₁, t₀, w₁, q, c, h', t₁, w₃, t₂, r, eo, hv₁, eb, eq, ec, ⟨v₂, w₂, hv₂, e₂, eh⟩, e₃, er,
    h k t₂ r _ nil hd u dr hk ht₂ rfl hn hr⟩
variable {hd : Fin ρ.n → Dig} {u : Fin ρ.n → Values ρ} (dr : Drawn toy (group toy fresh) u)
/-- F gives the byte 255 for each tag and gate. -/
def pass (j l : Fin ρ.n) : B 80 := if l ∈ S.1.erase j then fun _ => 255 else 0
/-- The Reveal value of party j, and the session that the parties name. -/
def sent (u : Fin ρ.n → Values ρ) (j : Fin ρ.n) : Seed × (Fin ρ.n → B 80) := (BoundSessions.Masked.gated (u j).sd (pass toy S j), pass toy S j)
abbrev session (g : Group (G (fns ρ) (caps toy))) (u : Fin ρ.n → Values ρ) (hd : Fin ρ.n → Dig) :=
  sessionOf (oracles toy) g S (fun j => (u j).commit) (∑ j ∈ S.1, paddedAt g (u j)) [] [] hd
include hi in
theorem value_eq (j lab) : valueAt (s j) S (u j).sd lab = sent toy S u j := by
  have := hi j; generalize s j = z at this ⊢; subst this; rfl
theorem cleared_eq (j) (hj : j ∈ S.1) : cleared S (sent toy S u) j = (u j).sd := by
  have : (fun l => if l ∈ S.1.erase j then (sent toy S u l).2 j else 0) = pass toy S j := funext fun l => by
    unfold sent pass; split
    · rename_i h; exact if_pos (mem_erase.2 ⟨(ne_of_mem_erase h).symm, hj⟩)
    · rfl
  rw [cleared, this]; exact fold_twice _ _ _
include dr hi hz hρ in
theorem sign_all (j) {sd t} (e : ∀ k, sd (mem S k) = (u (mem S k)).sd) (tg : ∀ l ∈ S.1.erase j, t l = fun _ => 255) :
    signedAt (oracles toy) (s j) (group toy fresh) (session toy S (group toy fresh) u hd) (u j) sd t = some fun _ => some (resp toy S j) := by
  rw [signedAt, if_pos (show Tagged (s j) _ t from fun l hl => (tg l (hi j ▸ hl)).trans (funext fun i =>
    (show B.take 32 (fun _ : Fin 80 => (255 : Fin 256)) i = 255 from dif_pos (by have := i.isLt; omega)).symm))]
  generalize hc : bare (session toy S (group toy fresh) u hd) = c
  have cS : c.S = S := hc ▸ rfl
  have op (l) : (opensAt (oracles toy) (group toy fresh) c sd l).1 = c.commits l := by
    unfold opensAt; split
    · rename_i hl; rw [onto S (P := fun j => sd j = (u j).sd) e l (cS ▸ hl), dr.2, ← hc]; rfl
    · rfl
  have pk (pad k) := Option.isSome_iff_exists.1 (show (picksAt (oracles toy) (group toy fresh) c pad k).isSome from picked toy _ _ _)
  have K := (masked_facts ρ hρ).2.1
  rw [signAt, if_pos ⟨op, ⟨0, by omega⟩, picked toy _ _ _⟩]
  refine congrArg some (funext fun k => ?_)
  obtain ⟨p, hp⟩ := pk (∑ l, (opensAt (oracles toy) (group toy fresh) c sd l).2) k
  rw [answersAt, hp, Option.bind_some, Whole.answered toy (hz j), dr.1, Option.getD_some, hi, cS]
theorem tags_eq {j l} (hj : j ∈ S.1) (hl : l ∈ S.1.erase j) : tagsFor (sent toy S u) j l = fun _ => 255 := by
  unfold tagsFor sent pass; dsimp only
  rw [if_pos (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, hj⟩)]
  exact funext fun i => dif_pos (by have := i.isLt; omega)
theorem value_length (hρ : ρ ∈ served) (j) (hj : j ∈ S.1) (z) : (valueBytes j S z).length + 32 = 80 * ρ.t := by
  have := (masked_sizes hρ).1
  have c : (S.1.erase j).card = ρ.t - 1 := by rw [card_erase_of_mem hj]; exact congrArg (· - 1) S.2
  rw [valueBytes, List.length_append, length_B, beside, row_length, listOf_length, c]; omega
include Co dr hρ in
theorem revealed_step {t} (ht : R.desk (group toy fresh) t (desk toy S (group toy fresh) hd u)) {e : Fin ρ.t → Text}
    (he : ∀ j, bytes (e j).val = valueBytes (mem S j) S (sent toy S u (mem S j))) : ∃ g t', Whole.Step (coordinator.Session.revealed t y) e g t' ∧
      (∀ j, bytes (g j).val = signRequest (mem S j) (hd (mem S j)) S (cleared S (sent toy S u)) (tagsFor (sent toy S u) (mem S j))) ∧
      R.desk (group toy fresh) t' (deskAt toy S (group toy fresh) hd u) := by
  have K := (masked_facts ρ hρ).2.1
  obtain ⟨v₃, hv₃, l₃⟩ := slice_of (few S toy.small) e
  obtain ⟨⟨r, t'⟩, e₄, h₄⟩ := spec_imp_exists (Co.revealed t _ v₃ ht)
  simp only [AtStage, uncurry', show (desk toy S (group toy fresh) hd u).S = S from rfl, hv₃] at h₄
  rw [if_neg (by simp [l₃, desk]), none_named S fun j c => c (by rw [entry_mem, he]; exact value_length toy S hρ _ (mem_mem S j) _)] at h₄
  have h₄ := h₄ (sent toy S u) (onto S fun j => (entry_mem ..).trans (he j))
  have op (j) (hj : j ∈ S.1) : hs (oracles toy) (.commit (group toy fresh).gid j (cleared S (sent toy S u) j)) = ((u j).commit, (u j).pad) := by
    rw [cleared_eq toy S j hj]; exact dr.2 j
  have pads : ∑ j ∈ S.1, (hs (oracles toy) (.commit (group toy fresh).gid j (cleared S (sent toy S u) j))).2 = ∑ j ∈ S.1, (u j).pad :=
    sum_congr rfl fun j hj => by rw [op j hj]
  simp only [desk, pads, desk_picked, filter_true, card_univ, Fintype.card_fin] at h₄
  rw [if_neg (by
    rintro (⟨j, hj, c⟩ | c)
    exacts [c (by rw [op j hj]), Option.isSome_iff_ne_none.1 (desk_picked toy _ _ ⟨0, by omega⟩) (c _)])] at h₄
  obtain ⟨⟨w₄, rfl, hw₄⟩, ht'⟩ := h₄
  obtain ⟨g, eg, hg⟩ := texts_mem S hw₄
  exact ⟨g, t', ⟨v₃, w₄, hv₃, e₄, eg⟩, hg, ht'⟩
include dr hi hz hρ in
theorem signed_on (j) {α : Type} {r : Res α} {P} (e : OnSign (oracles toy) (group toy fresh) (s (mem S j))
    ⟨fun _ => true, fun _ => none, fun _ => some (u (mem S j), session toy S (group toy fresh) u hd)⟩ (hd (mem S j)) (session toy S (group toy fresh) u hd)
    (signRequest (mem S j) (hd (mem S j)) S (cleared S (sent toy S u)) (tagsFor (sent toy S u) (mem S j))) r P) :
    Gives r (P · fun _ => some (resp toy S (mem S j))) :=
  on_sign (sign_all toy hρ hi hz S dr _ (fun k => cleared_eq toy S _ (mem_mem S k)) fun _ => tags_eq toy S (mem_mem S j)) (by rw [hi]; exact e)
include Co Sg hi hz hρ in
theorem usual (gy : dig y.gid = (group toy fresh).gid) (md : Form.mode ≠ .wanted) :
    Opens y (x ∘ mem S) (Usual y (x ∘ mem S)) := opens_of toy Co Sg hi S fun k t r n nil hd u dr hk ht hn he hr => by
  have := fun j => reveal_step (Sg (mem S j)) (by rw [hi]; exact mem_mem S j) hn (hk j) (by rw [hi]) (r j) (hr j) he gy
  choose p z e ep ez he' hv using this
  simp only [value_eq toy hi S, hi] at he'
  refine ⟨p, z, e, fun j => ⟨ep j, ez j⟩, ?_⟩
  obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr ht he'
  unfold Whole.Ends
  cases m : Form.mode <;> dsimp only
  · have := fun j => spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).sign (z j) _ _ (g j).deref (hv j) rfl)
    choose o eo ho using this
    have := fun j => signed_on toy hρ hi hz S dr j (by have := ho j; rwa [if_neg (not_not.2 m), deref_val, hg] at this)
    choose o' e' ho' using this
    exact ⟨g, t', o', sg, fun j => e' j ▸ eo j, signed_step toy hρ Co.toDesks S dr (by simp [m]) ht' ho'⟩
  · have := fun j => spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).flag (z j) _ _ (g j).deref (hv j) rfl)
    choose o eo ho using this
    have := fun j => signed_on toy hρ hi hz S dr j (by have := ho j; rwa [if_neg (not_not.2 m), deref_val, hg] at this)
    choose o' e' ho' hf using this
    exact ⟨g, t', fun j => (o' j).1, fun j => (o' j).2, sg, fun j => e' j ▸ eo j,
      responds_step toy hρ Co.toDesks (fun j => (Sg j ⟨fun _ => true, fun _ => none, fun _ => none⟩).toGuards) S dr m ht' hf ho'⟩
  · exact absurd m md
include Co Sg hi hz hρ in
theorem paired (gy : dig y.gid = (group toy fresh).gid) (two : ρ.t = 2) :
    Opens y (x ∘ mem S) (Paired y (x ∘ mem S)) := opens_of toy Co Sg hi S fun k t r n nil hd u dr hk ht hn he hr => by
  have md : Form.mode ≠ .wanted := fun m => by
    obtain ⟨a, -⟩ | ⟨-, -, a⟩ := served_cases hρ
    exacts [absurd (m.symm.trans a) nofun, absurd (a m) (by omega)]
  let i : Fin ρ.t := ⟨0, by omega⟩; let j : Fin ρ.t := ⟨1, by omega⟩
  have ne : i ≠ j := fun e => absurd (congrArg Fin.val e) Nat.zero_ne_one
  have each {P : Fin ρ.t → Prop} (h₀ : P i) (h₁ : P j) (l) : P l := by
    obtain e | e : l = i ∨ l = j := by have := l.isLt; simp only [i, j, Fin.ext_iff]; omega
    exacts [e ▸ h₀, e ▸ h₁]
  have other {k l : Fin ρ.t} (kl : k ≠ l) (z) : z ∈ S.1.erase (mem S k) ↔ z = mem S l := ⟨fun h =>
    onto S (P := fun z => z ≠ mem S k → z = mem S l) (fun m c => congrArg _ (Fin.ext (by
      have := m.isLt; have := k.isLt; have := l.isLt; have := Fin.val_ne_of_ne kl; have := Fin.val_ne_of_ne fun e => c (congrArg _ e); omega)))
      z (mem_of_mem_erase h) (ne_of_mem_erase h), fun e => e ▸ mem_erase.2 ⟨fun c => kl (mem_inj S c).symm, mem_mem S l⟩⟩
  have gate {k l : Fin ρ.t} (kl : k ≠ l) : (sent toy S u (mem S k)).1 = xor (u (mem S k)).sd fun _ => 255 := by
    rw [sent, BoundSessions.Masked.gated, fold_one _ (mem S l) (fun z c => by
      rw [pass, if_neg (mt (other kl z).1 c)]; exact drop_const 0) _ _ (List.nodup_finRange _),
      if_pos (List.mem_finRange _), pass, if_pos ((other kl _).2 rfl), drop_const]
  have val : valueBytes (mem S i) S (sent toy S u (mem S i)) = (xor (u (mem S i)).sd fun _ => 255).bytes ++ List.replicate 80 255 := by
    have : beside (mem S i) S = [mem S j] := List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (listOf_nodup _) (List.nodup_singleton _)).2
      fun z => by rw [mem_listOf, other ne, List.mem_singleton])
    rw [valueBytes, this, gate ne, List.flatMap_singleton, sent]; dsimp only
    rw [pass, if_pos ((other ne _).2 rfl), B.bytes, B.bytes, List.ofFn_const]
  obtain ⟨p, z, e, ep, ez, he', hv⟩ := reveal_step (Sg (mem S i)) (by rw [hi]; exact mem_mem S i) hn (hk i) (by rw [hi]) (r i) (hr i) he gy
  rw [value_eq toy hi S, hi] at he'
  have le : e.val.length = 128 := by simpa [val] using congrArg List.length he'
  have K := (masked_facts ρ hρ).1
  have lr : (r j).val.length < 2 ^ 20 := by
    have := congrArg List.length (members_eq S.1 fun l => (u l).commit)
    have l := congrArg List.length (hr j)
    rw [row_length, listOf_length, S.2] at this
    simp only [revealBytes, this, wraps_length, le16, List.length_append, List.length_cons, List.length_nil, length_B, Rust.bytes_length] at l
    change _ = _ + _ + 64 * ρ.t + _ + _ + _ at l
    omega
  obtain ⟨_, eb, hb⟩ := spec_imp_exists (Co.pair t _ (no toy (mem S i)) (r j).deref e.deref ht (by simp only [Room, Slice.length, deref_val]; scalar_tac))
  rw [if_neg (by rintro (c | c | c); exacts [c two, c rfl, c _ (mem_mem S i) rfl]), if_pos (by simp [Slice.length, deref_val, le])] at hb
  obtain ⟨c, rfl, hc⟩ := hb
  rw [deref_val, deref_val] at hc
  have lc : c.deref.length - 128 = (bytes (r j).val).length := by simp [Slice.length, deref_val, hc, le]
  let st : Store (fns ρ) (caps toy) := ⟨fun _ => true, fun _ => some (u (mem S j), S, hd), fun _ => none⟩
  obtain ⟨_, eq, hq⟩ := spec_imp_exists ((Sg (mem S j) st).readPair (k j) (hd (mem S j)) _ c.deref (hk j))
  rw [if_neg (by simp [two, Slice.length, deref_val, hc, le]), lc, deref_val, hc, bytes_append, List.take_left, List.drop_left, hr] at hq
  obtain ⟨⟨q, o⟩, rfl, hq, ho⟩ := on_reveal (by rw [hi]; exact mem_mem S j) (by rw [hi]) hq
  have lo : o.deref.length = 128 := by simpa [Slice.length, deref_val, le] using congrArg List.length ho
  have on {α : Type} {μ r P} (m : Form.mode = μ) (h : OnPair (α := α) (oracles toy) μ (group toy fresh) (s (mem S j)) st (dig y.gid = (group toy fresh).gid ∧ Approves n nil nil S [] [])
      (hd (mem S j)) S (fun l => (u l).commit) (∑ l ∈ S.1, paddedAt (group toy fresh) (u l)) [] [] o.deref r P) :
      Gives r (P (valueBytes (mem S j) S (sent toy S u (mem S j))) · fun _ => some (resp toy S (mem S j))) := by
    rw [OnPair, if_neg (by rw [lo]; simp [two]), if_neg (by simp [m, Approves, hn, he, gy]),
      step_reveal _ _ _ _ _ _ _ _ _ _ _ (by rw [hi]; exact mem_mem S j) (by decide)] at h
    simp only [st, Option.elim_some, hi, if_true, value_eq toy hi S] at h
    obtain ⟨_, ⟨⟩, z, h₁, h₂⟩ := h
    obtain rfl : _ = z := Option.some.inj ((Function.update_self (hd (mem S j)) _ fun _ => none).symm.trans h₁)
    rw [step_sign, deref_val, ho, he', val] at h₂
    simp only [Function.update_self, Option.elim_some] at h₂
    refine gives h₂ (sign_all toy hρ hi hz S dr (mem S j) (each ?_ ?_) fun l _ => ?_)
    · simp only [early, hi]
      rw [if_neg fun e => ne (mem_inj S e), ← fix_of_take (m := 48) _ le_rfl, List.take_left' (length_B _), fix_B, sent]
      dsimp only
      rw [pass, if_pos ((other ne.symm _).2 rfl), drop_const, xor_twice]
    · simp only [early, hi, if_true]
      rw [gate ne.symm, tail_const _ _ _ (by decide), xor_twice]
    · exact tail_const _ _ _ (by decide)
  have cut {reply : Text} {rest} (h : bytes reply.val = valueBytes (mem S j) S (sent toy S u (mem S j)) ++ rest) :
      ∃ e' m', pair.Session.split_reply t 2#u16 reply.deref = ok (.Ok (e', m')) ∧
        bytes e'.val = valueBytes (mem S j) S (sent toy S u (mem S j)) ∧ bytes m'.val = rest := by
    have lv : (valueBytes (mem S j) S (sent toy S u (mem S j))).length = 128 := by have := value_length toy S hρ _ (mem_mem S j) (sent toy S u (mem S j)); omega
    obtain ⟨_, es, h₁⟩ := spec_imp_exists (Co.split t _ 2#u16 reply.deref ht)
    rw [if_neg (by have := congrArg List.length h; simp [Slice.length, deref_val, lv] at this ⊢; omega)] at h₁
    obtain ⟨⟨e', m'⟩, rfl, h₂, h₃⟩ := h₁
    exact ⟨e', m', es, by rw [h₂, deref_val, bytes_take, h, List.take_left' lv], by rw [h₃, deref_val, bytes_drop, h, List.drop_left' lv]⟩
  by_cases m : Form.mode = .flags
  · obtain ⟨_, ef, hf⟩ := spec_imp_exists ((Sg (mem S j) st).flagPair q _ _ _ _ _ _ _ y.gid n nil nil o.deref hq rfl)
    obtain ⟨⟨c', reply⟩, rfl, h₁, h₂⟩ := on m hf
    obtain ⟨e', m', es, h₃, h₄⟩ := cut h₁
    obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr ht (e := Function.update (fun _ => e) j e') (each (by simpa [ne] using he') (by simpa using h₃))
    obtain ⟨_, eo, h₅⟩ := spec_imp_exists ((Sg (mem S i) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).flag z (hd (mem S i)) _ (g i).deref hv rfl)
    rw [if_neg (not_not.2 m), deref_val, hg] at h₅
    obtain ⟨⟨c₀, m₀⟩, rfl, h₆, h₇⟩ := signed_on toy hρ hi hz S dr i h₅
    refine ⟨i, j, _, _, p, z, _, g, Function.update (fun _ => m₀) j m', c, q, o, t', reply, ne, ep, by simpa [ne] using ez, by simpa [ne] using eb, eq,
      by simpa using es, sg, ?_⟩
    rw [if_pos m]
    exact ⟨Function.update (fun _ => c₀) j c', by simpa using ef, by simpa [ne] using eo,
      responds_step toy hρ Co.toDesks (fun j => (Sg j st).toGuards) S dr m ht'
        (each (by simpa [ne] using h₇) (by simpa using h₂)) (each (by simpa [ne] using h₆) (by simpa using h₄))⟩
  · have pl : Form.mode = .plain := by revert m md; cases Form.mode <;> simp
    obtain ⟨_, ef, hf⟩ := spec_imp_exists ((Sg (mem S j) st).signPair q _ _ _ _ _ _ _ y.gid n nil nil o.deref hq rfl)
    obtain ⟨reply, rfl, h₁⟩ := on pl hf
    obtain ⟨e', m', es, h₃, h₄⟩ := cut h₁
    obtain ⟨g, t', sg, hg, ht'⟩ := revealed_step toy hρ Co S dr ht (e := Function.update (fun _ => e) j e') (each (by simpa [ne] using he') (by simpa using h₃))
    obtain ⟨_, eo, h₅⟩ := spec_imp_exists ((Sg (mem S i) ⟨fun _ => true, fun _ => none, fun _ => some _⟩).sign z (hd (mem S i)) _ (g i).deref hv rfl)
    rw [if_neg (not_not.2 pl), deref_val, hg] at h₅
    obtain ⟨m₀, rfl, h₆⟩ := signed_on toy hρ hi hz S dr i h₅
    refine ⟨i, j, _, _, p, z, _, g, Function.update (fun _ => m₀) j m', c, q, o, t', reply, ne, ep, by simpa [ne] using ez, by simpa [ne] using eb, eq,
      by simpa using es, sg, ?_⟩
    rw [if_neg m]
    exact ⟨ef, by simpa [ne] using eo, signed_step toy hρ Co.toDesks S dr m ht' (each (by simpa [ne] using h₆) (by simpa using h₄))⟩
end
end Rime.Tie.Gated.Witness
