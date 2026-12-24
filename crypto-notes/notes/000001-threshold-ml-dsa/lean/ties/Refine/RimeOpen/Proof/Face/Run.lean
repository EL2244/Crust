import Refine.RimeOpen.Proof.Face.RunSteps
/-! # Runs of the public calls keep the premises on sparing -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} {α : Type} [X : rime.Ext]
section
variable (x : OpenSigner) (y : group.Group) (i : Fin ℓ.n) (S : SignerSet (G φ κ)) (u : Table ℓ) (z : OpenSession)
/-- A value that is held for party i is empty, or its own value for the next step. -/
def Quiet (b : Bytes) : Prop := b = [] ∨ (∃ w, Seated x.x y i S z (.reveal w b)) ∨ Seated x.x y i S z (.sign b)
def DueAt (step : host.Step) : Prop := ∃ w ∈ u.waits, ∃ q, w i = .due step q
variable (O g)
def Sits : Seat → Prop
  | .mute => True
  | .offer _ => False
  | .commit c m => Seated x.x y i S z (.commit c ((bytes m.val).drop 64)) ∧ DueAt i u .Commit ∧ u.Answers O g i (bytes m.val)
  | .idle c => Seated x.x y i S z (.idle c) ∨
      ∃ z₀ b, Seated x.x y i S z₀ (.idle c) ∧ Asks y i S z₀ z b ∧ Room (b.length + 8192) ∧ ∃ w ∈ u.waits, w i = .due .Reveal (bytes b.val)
  | .reveal w m => Seated x.x y i S z (.reveal w ((bytes m.val).drop 64)) ∧ DueAt i u .Reveal ∧ u.Answers O g i (bytes m.val)
  | .early w => ∃ m, Seated x.x y i S z (.reveal w m) ∧ ∃ v ∈ u.waits, v i = .held m
  | .both m => ∃ own a b, (bytes m.val).drop 64 = a ++ b ∧ Seated x.x y i S z (.both own a b) ∧ DueAt i u .Pair ∧
      (∀ w ∈ u.waits, ∀ j ∈ S.1, j ≠ i → w j = .held own) ∧ u.Answers O g i (bytes m.val)
  | .sign m => Seated x.x y i S z (.sign ((bytes m.val).drop 64)) ∧ DueAt i u .Sign ∧ u.Answers O g i (bytes m.val)
structure Open (s : Seat) : Prop where
  set : u.signers = S.1
  begun : ∃ a, Begun y i S z a
  quiet : ∀ w ∈ u.waits, ∀ b, w i = .held b → Quiet x y i S z b
  sits : Sits O g x y i S u z s
end
variable (O g) in
structure Keeps (x : OpenSigner) (y : group.Group) (i : Fin ℓ.n) (u : Table ℓ) (s : Seat) : Prop where
  idle : u.batch = none → s = .mute ∨ ∃ m o, s = .offer m ∧ Offered x.x o ((bytes m.val).drop 64)
  runs : ∀ z, u.batch = some z → ∃ S : SignerSet (G φ κ), Open O g x y i S u z s
variable {x : OpenSigner} {y : group.Group} {a : Held (G φ κ)} {S : SignerSet (G φ κ)} {u : Table ℓ} {z : OpenSession} {s : Seat}
theorem keeps_closed {i} (h : u.batch = none) : Keeps O g x y i u .mute := ⟨fun _ => .inl rfl, fun _ c => nomatch h.symm.trans c⟩
theorem keeps_open {i} (hz : u.batch = some z) (h : Open O g x y i S u z s) : Keeps O g x y i u s :=
  ⟨fun c => (nomatch c.symm.trans hz), fun _ c => by cases hz.symm.trans c; exact ⟨S, h⟩⟩
theorem Keeps.drop {i} (h : Keeps O g x y i u s) : Keeps O g x y i u .mute :=
  ⟨fun _ => .inl rfl, fun z c => (h.runs z c).imp fun _ o => ⟨o.set, o.begun, o.quiet, trivial⟩⟩
omit X in
theorem due_clash {i} {a b : host.Step} (h : DueAt i u a) {w q} (hw : u.waits = some w) (e : w i = .due b q) : a = b := by
  obtain ⟨w', hw', q', e'⟩ := h
  cases hw.symm.trans hw'; cases e.symm.trans e'; rfl
omit X in
theorem due_value {i step v} (h : DueAt i u step) : u.value v i = (u.slot v i).drop 64 := by
  obtain ⟨w, hw, q, e⟩ := h
  rw [Table.value, show u.waits = some w from hw, Option.elim_some, e]
omit X in
theorem due_brings {i step v m} (h : DueAt i u step) (e : (u.slot v i).drop 64 = m) : u.Brings O g v i m := fun w hw => by
  obtain ⟨w', hw', q, e'⟩ := h
  cases (show u.waits = some w from hw).symm.trans hw'
  rw [e']; exact fun _ => e
omit X in
theorem not_peer {i step} (h : DueAt i u step) (c : step ≠ .Pair) : ¬ u.Peer i := fun ⟨_, _, hw, _, e⟩ => c (due_clash h hw e)
def stepOf : Owes → ℕ | .commit .. => 0 | .idle _ => 1 | .reveal .. | .both .. => 2 | .sign _ => 3
variable {R : Links φ κ} {J : OpenSession → Record φ κ → Prop} {F : OpenCoordinator → Table ℓ → Prop} (hℓ : ℓ ∈ lines) (hS : Signs O R x.x g a)
  (hJ : Judges O g J y) (sound : ∀ k c m r s, φ.sign k c m r = some s → φ.verify (φ.pub k) c m s) (listed : g.vs a.i = some (φ.pub a.ks))
  (D : DeskFace O g J F y)
include hS hJ sound listed in
theorem at_step {w} (h : Seated x.x y a.i S z w) : ∃ t, J z t ∧ t.S = S ∧ a.i ∈ S.1 ∧ t.step = stepOf w := by
  obtain ⟨t, k, h1, rfl, h3, h4⟩ := seated hS hJ sound listed h
  exact ⟨t, h1, rfl, h3.mem, by cases w <;> exact h4.1⟩
include hS hJ sound listed in
theorem asked_step {c z₀ b} (h : Seated x.x y a.i S z₀ (.idle c)) (q : Asks y a.i S z₀ z b) : ∃ t, J z t ∧ a.i ∈ S.1 ∧ t.step = 2 := by
  obtain ⟨t, h1, rfl, h3, -⟩ := at_step hS hJ sound listed h
  obtain ⟨-, _, -, h⟩ := asks hJ h1 h3 q
  exact ⟨_, h, h3, rfl⟩
def said : Owes → Bytes | .commit _ m | .reveal _ m | .both _ m _ | .sign m => m | .idle _ => [0]
include hℓ hS hJ sound listed in
theorem said_ne {w} (h : Seated x.x y a.i S z w) : said w ≠ [] := fun e => by
  obtain ⟨t, k, -, -, -, h⟩ := seated hS hJ sound listed h
  have := (OpenTie.line_sizes ℓ hℓ).2.2.2.1
  replace e := congrArg List.length e
  cases w with
  | commit => obtain ⟨-, -, -, _, rfl⟩ := h; simp [said, commitBytes] at e
  | idle => cases e
  | reveal => obtain ⟨-, -, _, -, -, _, -, rfl⟩ := h; simp [said, revealBytes] at e
  | both => obtain ⟨-, -, _, -, ⟨_, -, rfl⟩, -⟩ := h; simp [said, revealBytes] at e
  | sign => obtain ⟨-, _, -, -, rfl⟩ := h; simp [said, signBytes, codesBytes] at e; omega
/-- A value behind the head of the due request answers. -/
theorem Framed.answers (hX : Computes φ O) (hg : dig x.x.g.gid = g.gid) (hi : x.x.share.i.val = number a.i) {step q v m} (h : Framed x step q v m)
    (hq : Room q.length) (n : bytes v.val ≠ []) (mem : a.i ∈ u.signers) {w} (hw : u.waits = some w) (d : w a.i = .due step (bytes q.val)) :
    u.Answers O g a.i (bytes m.val) := by
  obtain ⟨c, e, h⟩ := h
  have hc := at_ok (Host.head_spec hX step hq _ _) e
  rw [hg, hi] at hc
  refine ⟨mem, w, hw, step, _, d, ?_, bytes v.val, by rw [h, bytes_append, hc]; rfl⟩
  have := List.length_pos_iff.2 n
  rw [h, bytes_append, List.length_append, Rust.bytes_length c.val, c.property]
  simpa using this
variable {k k' : OpenCoordinator} (hk : F k u)

/-! ## No call convicts -/
section
variable (hz : u.batch = some z) {t} (ht : J z t) (v : Slice Text)
include hJ D hk hz ht
theorem off_committed {i : Fin ℓ.n} (c : t.step ≠ 0) : k.committed y v ⦃ r _ => Spared r i ⦄ :=
  spec_mono (D.committed k u v hk) fun _ p => turn_spared p hz fun _ ⟨w, _, h⟩ =>
    inner_spared h (spec_mono (hJ.committed z t w ht) fun _ h => off_step h c) fun _ _ q => ok_spared q.1
theorem off_signed {i : Fin ℓ.n} (c : t.step ≠ 3) : k.signed y v ⦃ r _ => Spared r i ⦄ :=
  spec_mono (D.signed k u v hk) fun _ p => turn_spared p hz fun _ ⟨w, _, h⟩ =>
    inner_spared h (spec_mono (hJ.signed z t w ht) fun _ h => off_step h c) fun _ _ q => ok_spared q.1
theorem off_revealed {i} (np : ¬ u.Peer i) (c : t.step ≠ 2) : k.revealed y v ⦃ r _ => Spared r i ⦄ :=
  revealed_other D hk hz np fun _ w _ _ _ => spec_mono (hJ.revealed z t w ht) fun _ h => off_step h c
end
include hℓ hS hJ sound listed D hk
theorem values_spared (hz : u.batch = some z) (h : Open O g x y a.i S u z s) (v : Slice Text) (hv : Brought y a.i k s v) :
    k.committed y v ⦃ r _ => Spared r a.i ⦄ ∧ k.revealed y v ⦃ r _ => Spared r a.i ⦄ ∧ k.signed y v ⦃ r _ => Spared r a.i ⦄ := by
  have P := faceSpares hℓ hJ D (fair hS hJ sound listed (S := S))
  obtain ⟨b, B⟩ := h.begun
  have reveal {w m} (e : Seated x.x y a.i S z (.reveal w m)) (np : ¬ u.Peer a.i) (hb : u.Brings O g v.val a.i m) :
      k.committed y v ⦃ r _ => Spared r a.i ⦄ ∧ k.revealed y v ⦃ r _ => Spared r a.i ⦄ ∧ k.signed y v ⦃ r _ => Spared r a.i ⦄ := by
    obtain ⟨t, ht, -, -, st⟩ := at_step hS hJ sound listed e
    exact And.intro (off_committed (i := a.i) hJ D hk hz ht v (by simp [st, stepOf])) (And.intro (P.revealed k u z w m v hk h.set hz e np hb)
      (off_signed (i := a.i) hJ D hk hz ht v (by simp [st, stepOf])))
  have sign {m} (e : Seated x.x y a.i S z (.sign m)) (np : ¬ u.Peer a.i) (hb : u.Brings O g v.val a.i m) :
      k.committed y v ⦃ r _ => Spared r a.i ⦄ ∧ k.revealed y v ⦃ r _ => Spared r a.i ⦄ ∧ k.signed y v ⦃ r _ => Spared r a.i ⦄ := by
    obtain ⟨t, ht, -, -, st⟩ := at_step hS hJ sound listed e
    exact And.intro (off_committed (i := a.i) hJ D hk hz ht v (by simp [st, stepOf])) (And.intro (off_revealed hJ D hk hz ht v np (by simp [st, stepOf]))
      (P.signed k u z m v hk h.set hz e hb))
  by_cases c : u.Answers O g a.i (u.slot v.val a.i)
  · obtain ⟨m, hm, em⟩ := brought_of hℓ D hk hv c
    have p := h.sits
    cases s <;> cases hm
    · exact p.elim
    · obtain ⟨t, ht, -, -, st⟩ := at_step hS hJ sound listed p.1
      exact ⟨P.committed k u z _ _ v hk h.set hz p.1 (due_brings p.2.1 (by rw [em])),
        off_revealed hJ D hk hz ht v (not_peer p.2.1 nofun) (by simp [st, stepOf]), off_signed hJ D hk hz ht v (by simp [st, stepOf])⟩
    · exact reveal p.1 (not_peer p.2.1 nofun) (due_brings p.2.1 (by rw [em]))
    · obtain ⟨own, m₁, m₂, e, p, d, -⟩ := p
      obtain ⟨t, ht, -, mem, st⟩ := at_step hS hJ sound listed p
      exact ⟨off_committed hJ D hk hz ht v (by simp [st, stepOf]),
        P.paired k u z own m₁ m₂ v hk h.set hz p ⟨h.set ▸ mem, d⟩ (due_brings d (by rw [← em, e])), off_signed hJ D hk hz ht v (by simp [st, stepOf])⟩
    · exact sign p.1 (not_peer p.2.1 nofun) (due_brings p.2.1 (by rw [em]))
  cases hw : u.waits with
  | none => exact P.mute k u z b v hk h.set hz B fun _ e => nomatch hw.symm.trans e
  | some w =>
    have brings {m} (e : ∀ n, w a.i = .held n → n = m) : u.Brings O g v.val a.i m := fun w' e' => by
      cases hw.symm.trans e'
      cases d : w a.i with
      | due => exact fun n => (c n).elim
      | held n => exact e n d
    cases d : w a.i with
    | due => exact P.mute k u z b v hk h.set hz B (brings fun _ e => nomatch d.symm.trans e)
    | held n =>
      have one {m} (e : n = m) : u.Brings O g v.val a.i m := brings fun _ e' => by cases d.symm.trans e'; exact e
      have np : ¬ u.Peer a.i := fun ⟨_, _, hw', _, e⟩ => by cases hw.symm.trans hw'; cases d.symm.trans e
      rcases h.quiet w hw n d with e | ⟨_, e⟩ | e
      exacts [P.mute k u z b v hk h.set hz B (one e), reveal e np (one rfl), sign e np (one rfl)]
theorem shielded (h : Keeps O g x y a.i u s) : Shielded y a.i k s where
  offer names := spec_mono (D.offer k u names hk) fun ⟨r, _⟩ p => by
    change (if _ then _ else _) at p
    split_ifs at p
    exacts [refused_spared p.1, gives_spared p.1 _]
  begin v salts hv hb := by
    by_cases c : u.batch.isSome
    · exact spec_mono (D.begin k u v salts hk hv) fun ⟨r, _⟩ p => refused_spared ((if_pos (.inl c)).mp p).1
    let T : SignerSet (G φ κ) := ⟨u.signers, signers_card hℓ (D.sound k u hk).1⟩
    have P := (faceSpares hℓ hJ D (fair hS hJ sound listed (S := T))).begin k u
    rcases h.idle (Option.not_isSome_iff_eq_none.1 c) with rfl | ⟨m, o, rfl, ho⟩
    · obtain ⟨r, e, _, -, _, -, ⟨o, m⟩, rfl, -⟩ := spec_imp_exists (hS.offer (arr _ (0 : Seed)))
      exact P o _ v salts hk rfl hv (.first e) fun n => by obtain ⟨_, c, -⟩ := brought_of hℓ D hk hb n; cases c
    · exact P o _ v salts hk rfl hv ho fun n => by obtain ⟨_, ⟨⟩, e⟩ := brought_of hℓ D hk hb n; rw [e]
  reveal ctx msg aud hm := spec_mono (D.reveal k u ctx msg aud hk hm) fun ⟨r, _⟩ p => by
    change (if _ then _ else _) at p
    split_ifs at p with c
    · exact refused_spared p.1
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨t, ht, -⟩ := (D.sound k u hk).2.2.1 z hz
    refine inner_spared (p z hz) (spec_mono (hJ.reveal z t ctx msg aud ht (by unfold Room at hm ⊢; omega)) fun ⟨r, _⟩ q => ?_) fun _ _ q => ok_spared q.1
    change (if _ then _ else _) at q
    split_ifs at q
    exacts [refused_spared q.1, gives_spared q.1 _]
  pair l b hb := by
    have early (n : ∀ i j q, ¬ u.Early O g l (bytes b.val) i j q) : k.request_pair y l b ⦃ r _ => Spared r a.i ⦄ :=
      spec_mono (D.pair k u l b hk) fun ⟨r, _⟩ p => refused_spared (p.1 n).1
    cases hz : u.batch with
    | none => exact early fun _ _ _ e => by have := e.1; rw [hz] at this; cases this
    | some z =>
      obtain ⟨S, h⟩ := h.runs z hz
      have P := faceSpares hℓ hJ D (fair hS hJ sound listed (S := S))
      obtain ⟨c, B⟩ := h.begun
      by_cases n : l.val = a.i.val + 1 ∧ u.Answers O g a.i (bytes b.val)
      swap; · exact P.unasked k u z c l b hk hz B (not_and.1 n)
      obtain ⟨m, hm, em⟩ := comes_of hℓ D hk (hb n.1) n.2
      have other {step} (d : DueAt a.i u step) (c : step ≠ .Reveal) : k.request_pair y l b ⦃ r _ => Spared r a.i ⦄ :=
        early fun i _ _ ⟨_, _, _, e, ⟨_, hw, ⟨_, q⟩, _⟩, _⟩ => by
          obtain rfl : i = a.i := Fin.ext (by omega)
          exact c (due_clash d hw q)
      have p := h.sits
      cases s <;> cases hm
      · exact p.elim
      · exact other p.2.1 nofun
      · exact P.beside k u z _ _ l b hk h.set hz p.1 fun _ _ => ⟨_, rfl, by rw [em]⟩
      · obtain ⟨_, _, _, -, -, d, -⟩ := p; exact other d nofun
      · exact other p.2.1 nofun
  values v hv := by
    cases hz : u.batch with
    | none =>
      have shut {β : Type} {r : Res β} {k' P} (p : Turn O g k u v r k' P) : Spared r a.i := refused_spared ((if_pos (.inl hz)).mp p).1
      exact ⟨spec_mono (D.committed k u v hk) fun _ => shut, spec_mono (D.revealed k u v hk) fun _ => shut, spec_mono (D.signed k u v hk) fun _ => shut⟩
    | some z => obtain ⟨S, h⟩ := h.runs z hz; exact values_spared hℓ hS hJ sound listed D hk hz h v hv
  heard m hm n l hl := by
    obtain ⟨b, e, p⟩ := spec_imp_exists ((D.shows k u hk).2.2.2.2.2 l m.deref)
    rw [e, p.2 ⟨a.i, hl, ?_⟩]
    rw [deref_val]
    cases hz : u.batch with
    | none =>
      rcases h.idle hz with rfl | ⟨_, _, rfl, -⟩ <;> cases hm
      exact (n rfl).elim
    | some z =>
      obtain ⟨S, o⟩ := h.runs z hz
      have p := o.sits
      cases s <;> cases hm
      exacts [p.elim, p.2.2, p.2.2, (by obtain ⟨_, _, _, -, -, -, -, p⟩ := p; exact p), p.2.2]
end Rime.Tie.OpenTie.Face
