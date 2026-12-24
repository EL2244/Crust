import Refine.Rime.Witness.Real.Statement
/-! # From a session of the model to the calls of the code -/
noncomputable section
namespace RimeReal
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime Rime.Tie Rime.Tie.Witness Rime.Tie.Witness.Whole Rime.Encoding Rime.Masked Finset
open Common hiding fixed Dig Seed
attribute [local irreducible] gaussianSample keyCheck cells Rime.choose Wide.intt
variable [Form] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) (g : Group (G φ κ)) (s : Fin ρ.n → Held (G φ κ)) (S : SignerSet (G φ κ))
set_option linter.unusedSectionVars false

/-- The handle on 48 zero bytes, the values of the parties on a salt of zeros, the session, and the desk after Reveal. -/
def handleAt : Dig := hs O (.handle 0)
def drawn (j : Fin ρ.n) : Values ρ := valuesAt O g (s j) (handleAt O) 0
def sessionOf : Session ρ (φ.world κ) :=
  sessionAt O g S (fun j => (drawn O g s j).commit) (∑ j ∈ S.1, paddedAt g (drawn O g s j)) [] message
def deskOf (stage : ℕ) (pad : Wraps ρ) (made : ℕ) : Desk φ κ := ⟨stage, S, fun _ => handleAt O, fun j => (drawn O g s j).commit,
  fun j => paddedAt g (drawn O g s j), [], message, pad, made, 0, fun _ => true, 0, 0⟩
abbrev last (made : ℕ) : Desk φ κ := deskOf O g s S 3 (∑ j ∈ S.1, (drawn O g s j).pad) made
def answers (j : Fin ρ.n) : Fin ρ.K → Option (Vec 5 Fq) := answersAt O (s j) (sessionOf O g s S) (drawn O g s j) ((last O g s S 0).pick O g)
variable {O g s S}
theorem mu_same (d : Desk φ κ) : muAt O g d.ctx d.msg = d.mu O g := by
  simp only [muAt, Desk.mu, digest, value_bind, value_pure, value_hf]
theorem opens_at (hi : ∀ j, (s j).i = j) (j) : hs O (.commit g.gid j (drawn O g s j).sd) = ((drawn O g s j).commit, (drawn O g s j).pad) := by
  unfold drawn; have := hi j; generalize s j = z at this ⊢; subst this; rfl
theorem sign_at (hi : ∀ j, (s j).i = j) (some : ∃ k, ((last O g s S 0).pick O g k).isSome) (j) :
    signAt O g (s j) (sessionOf O g s S) (drawn O g s j) (fun l => (drawn O g s l).sd) = .some (answers O g s S j) := by
  have op (l) : opensAt O g (sessionOf O g s S) (fun l => (drawn O g s l).sd) l =
      ((drawn O g s l).commit, if l ∈ S.1 then (drawn O g s l).pad else 0) := by
    unfold opensAt; show (if l ∈ S.1 then _ else _) = _
    split
    exacts [opens_at hi l, rfl]
  have pk : picksAt O g (sessionOf O g s S) (∑ l, (opensAt O g (sessionOf O g s S) (fun l => (drawn O g s l).sd) l).2) =
      (last O g s S 0).pick O g := funext fun k => by
    simp only [op, sum_ite_mem, univ_inter]
    rw [picksAt, pickAt, Desk.pick, ← mu_same, Desk.opened, Desk.sum]
    simp only [sessionOf, sessionAt, deskOf]
  rw [signAt, pk, if_pos ⟨fun l => by rw [op]; rfl, some⟩, answers]
variable [rime.Ext] {R : Links φ κ}
theorem reveals {x a} (Sg : ∀ st, Tie.Signs O R x g a st) {k hd v cms sum} (mem : a.i ∈ S.1) {n : U16} (named : n.val = setNo S.1)
    (hk : R.committed g a k hd v) (own : cms a.i = v.commit) (r : alloc.vec.Vec U8) (hr : bytes r.val = revealBytes hd S cms sum [] message)
    {nil msg : Slice U8} (hn : bytes nil.val = []) (hm : bytes msg.val = message) {id} (gy : dig id = g.gid) :
    ∃ q z e, session.Signer.read_reveal x k r.deref = ok (.Ok q) ∧ session.Signer.reveal x q id n nil msg = ok (.Ok (z, e)) ∧
      bytes e.val = v.sd.bytes ∧ R.revealed g a z hd (v, sessionAt O g S cms sum [] message) := by
  let st : Model.Store ρ (φ.world κ) := ⟨fun _ => true, fun _ => some v, fun _ => none⟩
  obtain ⟨r', e₁, -, h₁⟩ := spec_imp_exists ((Sg st).read k hd v r.deref hk)
  have h₁ := h₁ hd S cms sum [] message ⟨mem, by decide, by rw [deref_val, hr]⟩
  rw [if_neg (not_not.2 rfl), if_neg (not_not.2 own)] at h₁
  obtain ⟨q, rfl, hq⟩ := h₁
  obtain ⟨r', e₂, h₂⟩ := spec_imp_exists ((Sg st).reveal q v hd S cms sum [] message id n nil msg hq rfl)
  rw [if_neg (not_not.2 ⟨gy, named, hn, hm⟩)] at h₂
  have c := session_reveal O g a () st hd S cms sum [] message v rfl mem (by decide) own
  obtain ⟨sd, h3, z, hz, ⟨y, m⟩, rfl, h4, hy⟩ := h₂
  obtain rfl : _ = z := Option.some.inj (c.2.symm.trans hz)
  obtain rfl : _ = sd := Option.some.inj (c.1.symm.trans h3)
  exact ⟨q, y, m, e₁, e₂, h4, hy⟩
theorem closes (small : ρ.n ≤ 5) (md : Form.mode = .plain) {y} (Co : Coordinates O R y g) (gy : dig y.gid = g.gid) {x : Fin ρ.n → _}
    (Sg : ∀ j st, Tie.Signs O R (x j) g (s j) st) (hi : ∀ j, (s j).i = j) (full : ∀ j k, ((drawn O g s j).nonce k).isSome)
    (some : ∃ k, ((last O g s S 0).pick O g k).isSome) {σ} (fin : (last O g s S 0).first O g (answers O g s S) = .some σ) :
    ∃ sig : Text, bytes sig.val = σ ∧ Opens y (x ∘ mem S) (Closes y (x ∘ mem S) sig) := by
  let f := arr 48#usize (0 : Seed)
  have hf : Tie.seed f = 0 := fixed_arr 48#usize _
  have few := few S small
  have (j : Fin ρ.t) : ∃ o m, session.Signer.offer (x (mem S j)) f = ok (o, m) ∧ bytes m.val = (handleAt O).bytes ∧ R.offer g (s (mem S j)) o (handleAt O) := by
    obtain ⟨⟨o, m⟩, e, hd, a, b, c⟩ := spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => none⟩).offer f)
    have s := session_offer O g (s (mem S j)) ⟨fun _ => true, fun _ => none, fun _ => none⟩ (Tie.seed f)
    obtain rfl : hs O (.handle (Tie.seed f)) = hd := Option.some.inj (s.symm.trans a)
    rw [hf] at b c
    exact ⟨o, m, e, b, c⟩
  choose o m eo hm ho using this
  obtain ⟨v₁, hv₁, l₁⟩ := slice_of few m
  obtain ⟨salts, hsalt, l₀⟩ := slice_of few fun _ : Fin ρ.t => arr 32#usize (0 : Key)
  have lt : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right two_pos (show ρ.n ≤ 16 by omega))
  obtain ⟨r, eb, -, hb⟩ := spec_imp_exists (Co.begin ⟨.ofNatLT _ lt⟩ v₁ salts)
  have hb := hb S rfl
  rw [if_neg (by simp [l₁, l₀]), none_named S fun j => by rw [hv₁, entry_mem, hm]; simp] at hb
  obtain ⟨⟨t₀, w₁⟩, rfl, hw₁, ht₀⟩ := hb
  generalize hh : (fun j => fix 64 (entry v₁.val (listOf S.1) j)) = hd at ht₀
  have hd₀ (j) : hd (mem S j) = handleAt O := by rw [← hh, hv₁]; dsimp only; rw [entry_mem, hm, fix_B]
  obtain ⟨q, eq, hq⟩ := texts_of (f := fun _ : Fin ρ.t => B.bytes (handleAt O) ++ B.bytes (0 : Key)) (hw₁.trans (by
    rw [hv₁, hsalt]; exact List.ext_getElem (by simp) fun i _ _ => by simp [hm]; exact bytes_arr 32#usize 0))
  have := fun j => commit_step (Sg (mem S j)) (ho j) (q j) 0 (hq j) f (full _)
  choose k o' c ec hk hc using this
  obtain ⟨v₂, hv₂, l₂⟩ := slice_of few c
  obtain ⟨⟨r, t₁⟩, e₂, h₂⟩ := spec_imp_exists (Co.committed t₀ _ v₂ ht₀)
  simp only [AtStage, uncurry', hv₂] at h₂
  rw [if_neg (by simp [l₂]), none_named S fun j c => c ⟨_, (entry_mem ..).trans (hc j)⟩] at h₂
  obtain ⟨⟨w₂, rfl, hw₂⟩, ht₁⟩ := h₂ (fun j => ((drawn O g s j).commit, paddedAt g (drawn O g s j), hs O (.handle (Tie.seed f))))
    (onto S fun j => (entry_mem ..).trans (hc j))
  obtain ⟨h', eh, -⟩ := texts_mem S hw₂
  obtain ⟨nil, hn⟩ := some_slice [] (by decide)
  obtain ⟨msg, hg⟩ := some_slice message (by decide)
  have ln : nil.length = 0 := by simpa using congrArg List.length hn
  have lm : msg.length = 7 := by simpa using (congrArg List.length hg).trans (by decide : message.length = 7)
  obtain ⟨⟨r, t₂⟩, e₃, h₃⟩ := spec_imp_exists (Co.reveal t₁ _ nil msg ht₁ (by rw [Tie.Room, lm]; scalar_tac))
  simp only [uncurry', hn, hg] at h₃
  rw [if_neg (by simp [ln])] at h₃
  obtain ⟨⟨w₃, rfl, hw₃⟩, ht₂⟩ := h₃
  obtain ⟨r, er, hr⟩ := texts_mem S hw₃
  have := fun j => reveals (Sg (mem S j)) (by rw [hi]; exact mem_mem S j) (n := ⟨.ofNatLT _ lt⟩) rfl (hk j)
    (cms := fun l => (drawn O g s l).commit) (by rw [hi]; rfl) (r j) (by rw [hr, hd₀]; try rfl) hn hg gy
  choose p z e ep ez he hv using this
  obtain ⟨v₃, hv₃, l₃⟩ := slice_of few e
  obtain ⟨⟨r', t₃⟩, e₄, h₄⟩ := spec_imp_exists (Co.revealed t₂ _ v₃ ht₂)
  have sd (j) : fix 48 (entry v₃.val (listOf S.1) (mem S j)) = (drawn O g s (mem S j)).sd := by rw [hv₃, entry_mem, he, fix_B]; rfl
  have pad : ∑ j ∈ S.1, (hs O (.commit g.gid j (fix 48 (entry v₃.val (listOf S.1) j)))).2 = ∑ j ∈ S.1, (drawn O g s j).pad :=
    sum_congr rfl (onto S fun j => by rw [sd, opens_at hi])
  simp only [AtStage, uncurry', pad] at h₄
  obtain ⟨k₀, hk₀⟩ := some
  rw [if_neg (by simp [md]), if_neg (by simp [l₃]),
    none_named S fun j c => c ⟨by rw [hv₃, entry_mem, he, length_B], by rw [sd, opens_at hi]⟩, Option.elim_none,
    if_neg fun c => Option.isSome_iff_ne_none.1 hk₀ (c k₀)] at h₄
  obtain ⟨⟨w₄, rfl, hw₄⟩, ht₃⟩ := h₄
  obtain ⟨u, eu, hu⟩ := texts_mem S hw₄
  have := fun j => spec_imp_exists ((Sg (mem S j) ⟨fun _ => true, fun _ => none, fun _ => .some _⟩).sign (z j) _ _ (u j).deref (hv j) rfl)
  choose a ea ha using this
  have := fun j => on_sign (sign_at hi ⟨k₀, hk₀⟩ (mem S j)) (by
    have := ha j
    rwa [if_neg (not_not.2 md), deref_val, hu, hd₀, sign_same S (sd' := fun l => (drawn O g s l).sd) _ sd] at this)
  choose a' ea' ha' using this
  obtain ⟨v₄, hv₄, l₄⟩ := slice_of few a'
  obtain ⟨⟨r', t₄⟩, e₅, h₅⟩ := spec_imp_exists (Co.signed t₃ _ v₄ ht₃)
  simp only [AtStage, uncurry', hv₄] at h₅
  rw [if_neg (by simp [md]), if_neg (by simp [l₄]), none_named S fun j c => c ⟨_, (entry_mem ..).trans (ha' j), fun k h => ⟨trivial, by
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
    exact Option.isSome_iff_exists.2 ⟨_, h⟩⟩⟩] at h₅
  obtain ⟨⟨out, rfl, hout⟩, -⟩ := h₅ (answers O g s S) (onto S fun j => (entry_mem ..).trans (ha' j))
  obtain ⟨sig, rfl, hsig⟩ := Option.map_eq_some_iff.1 (hout.trans fin)
  exact ⟨sig, hsig, f, _, salts, nil, msg, o, o', k, m, v₁, t₀, w₁, q, c, h', t₁, w₃, t₂, r, eo, hv₁, eb, eq, ec, ⟨v₂, w₂, hv₂, e₂, eh⟩, e₃, er,
    hn, hg, p, z, e, u, a', t₃, v₄, t₄, fun j => ⟨ep j, ez j⟩, ⟨v₃, w₄, hv₃, e₄, eu⟩, fun j => ea' j ▸ ea j, hv₄, e₅⟩
end RimeReal
