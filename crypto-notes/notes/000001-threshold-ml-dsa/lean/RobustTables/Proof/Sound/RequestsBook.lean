import RobustTables.Proof.Sound.Stays

/-! # Progress: the book and the messages under List and later requests -/
noncomputable section
namespace RobustTables.Sound.Requests
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {V V' : Vault p} {B B' : Book p}

theorem path_hash {z : Bytes} {r} : Path (Vaults key g) (MoulinTables.hash (p := p) z) V r V' ↔ r = g.hash z ∧ V' = V := path_call
theorem path_vault {z : Ask p} {r} : Path (Vaults key g) (vault z) V r V' ↔ Vaults key g (.inr z) V r V' := path_call
theorem path_plus {κ l i y r} (h : V.shifts (κ, l, i) = some y) (e : Path (Vaults key g) (vault (.plus κ l i)) V r V') : r = y ∧ V' = V := by
  have e : (r, V') ∈ (Vault.answer key (.plus κ l i) V).support := path_vault.1 e
  simp only [Vault.answer, lookUp, h, Option.elim, map_pure] at e
  have := (PMF.mem_support_pure_iff _ _).1 e
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
theorem path_pick {l : Listing p} {κ i c r} (h : PickAt key g V l κ i c) (e : Path (Vaults key g) (pick key.pub l κ i) V r V') : r = some c ∧ V' = V := by
  obtain ⟨x, y, n, hx, hy, hn, rfl⟩ := h
  simp only [pick, hx, digest, path_bind, path_map, path_hash, path_pure] at e
  obtain ⟨_, _, e₁, _, _, ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, w, e₂, rfl⟩ := e
  obtain ⟨h₁, rfl⟩ := path_plus hy e₁
  rw [h₁] at e₂
  obtain ⟨rfl, e₃⟩ := path_each_still (P := fun j a => a = chalAt g.hash key l x y j) (fun j a t e => by
    simp only [challengeOf, path_bind, path_map, path_hash, path_pure] at e
    obtain ⟨_, ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := e
    exact ⟨rfl, by simp only [chalAt, hashAt, MoulinCores.commitment, Key.pub]⟩) e₂
  refine ⟨?_, rfl⟩
  rw [funext e₃, firstAdmitted_eq, hn]; rfl
theorem path_picks {l : Listing p} {κ} (cs : List Chal) (n : ℕ) {r} (h : ∀ k < cs.length, PickAt key g V l κ (n + k) (cs.getD k 0))
    (e : Path (Vaults key g) ((List.range' n cs.length).mapM (pick key.pub l κ)) V r V') : r = cs.map some ∧ V' = V := by
  induction cs generalizing n r with
  | nil => exact e
  | cons c cs ih =>
    simp only [List.length_cons, List.range'_succ, List.mapM_cons, path_bind, path_pure] at e
    obtain ⟨_, _, e₁, _, _, e₂, rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := path_pick (h 0 (by simp)) e₁
    obtain ⟨rfl, rfl⟩ := ih (n + 1) (fun k hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (by simpa using hk)) e₂
    exact ⟨rfl, rfl⟩

/-- The book after List, but for the records. -/
def listed (B : Book p) (j : p.Party) (l : Listing p) : Book p :=
  (B.setMarks j fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y).send j l.coin { view := { list := l } }
theorem book_list {j : p.Party} {l : Listing p} {a} (k : B.key = some key.pub) (pre : p.preparers = univ) (f : Formed X l) (hj : j ∈ l.signers)
    (free : ∀ y ∈ .coin l.coin :: l.items, B.mark j y = some .free) (took : ∀ x ∈ l.positions, B.took j x.attempt = x.commit)
    (e : Path (Vaults key g) (Book.step C C' Q (.list j l) B) V (a, B') V') :
    V' = V ∧ (∃ x, a = some x) ∧ ∃ r s, B' = { listed B j l with records := r, signed := s } := by
  have c : l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
      B.mark j (.coin l.coin) = some .free ∧ (∀ y ∈ l.items, B.mark j y = some .free) ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit :=
    ⟨pre ▸ subset_univ _, f.card, hj, f.some, f.short, f.nodup, free _ List.mem_cons_self, fun y h => free y (List.mem_cons_of_mem _ h), took⟩
  simp only [Book.step, k, Book.act, if_pos c, path_ite, path_map, path_pure, Prod.mk.injEq] at e
  rcases e with ⟨-, κ, e, rfl, rfl⟩ | ⟨-, ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨(path_vault.1 e).2, ⟨_, rfl⟩, _, _, rfl⟩
  · exact ⟨rfl, ⟨_, rfl⟩, _, _, rfl⟩
/-- The book after a later request, but for the records. -/
def stepped (B : Book p) (j : p.Party) (v : View p) (chals : List Chal) (n more : ℕ) : Book p :=
  (B.setMarks j fun y => if ∃ x ∈ (v.list.positions.drop n).take more, y = .kit x.kit then some (.masked v.list.coin) else B.mark j y).send j v.list.coin ⟨v, chals, n⟩
theorem book_step {j : p.Party} {v : View p} {chals more : List Chal} {toss D a} (k : B.key = some key.pub)
    (o : B.lists j v.list.coin = some ⟨v, chals, done v⟩) (ht : v.steps ≠ [] → v.toss = toss) (hD : D.length + done v = chals.length)
    (len : chals.length + more.length ≤ v.list.positions.length) (pos : 0 < D.length + more.length)
    (pk : ∀ k < more.length, PickAt key g V v.list toss (chals.length + k) (more.getD k 0))
    (e : Path (Vaults key g) (Book.step C C' Q (.step j v.list.coin toss D more.length) B) V (a, B') V') :
    V' = V ∧ (∃ x, a = some x) ∧
      ∃ r, B' = { stepped B j ⟨v.list, toss, v.steps ++ [(D, more.length)]⟩ (chals ++ more) chals.length more.length with records := r } := by
  have c : D.length = chals.length - done v ∧ chals.length + more.length ≤ v.list.positions.length ∧ 0 < D.length + more.length := ⟨by omega, len, pos⟩
  have t : (if v.steps = [] then toss else v.toss) = toss := by split; exacts [rfl, ht ‹_›]
  simp only [Book.step, k, Book.act, o, Option.elim_some, if_pos c, t, path_bind] at e
  obtain ⟨_, _, e₁, e⟩ := e
  obtain ⟨rfl, rfl⟩ := path_picks more _ pk e₁
  have fm : (more.map some).filterMap id = more := by simp [List.filterMap_map]
  rw [if_neg (by simp), fm] at e
  generalize Book.records _ v.list.coin = r at e
  cases r
  · obtain ⟨e, rfl⟩ := e; cases e; exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩
  · rw [Option.elim_some] at e
    rcases path_ite.1 e with ⟨-, e'⟩ | ⟨-, e', rfl⟩
    · obtain ⟨_, _, e₂, e', rfl⟩ := path_bind.1 e'
      cases e'
      exact ⟨(path_mapM (I := fun _ t => t = _) (P := fun _ _ => True) (fun b l s a t i e => ⟨(path_vault (z := .mask (Prod.fst b : Position).attempt b.1.kit b.2).1 e).2.trans i, trivial⟩) e₂ rfl).1,
        ⟨_, rfl⟩, _, rfl⟩
    · cases e'; exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩

/-! ## Messages -/
theorem mem_tags {σ : Setting X.R} {s : Secrets X.R} {j : p.Party} {v : View p} {u}
    (h : u ∈ (fixed g.rear (tags C' (fun v i k => asked (.tag v i j k)) σ s j (.step v))).support) :
    (sent v < done v → u.1 = g.tag v (.ofNat 16 (sent v)) j (.chain (σ.chain C' v s (.ofNat 16 (sent v)) j))) ∧ ∀ i : Fin 16, Released v i → ∀ b,
      u.2 i b = g.tag v i j (.seed b (if b then (σ.kit v i).accept C' (s.2 i) j else ((σ.kit v i).seeds C' (s.2 i) j).1)) := by
  have last {c} (h : u ∈ (fixed g.rear (do
      let k : Fin 16 → Bool → Tag ← each 16 fun i => if Released v i then do
          let t₀ ← asked (.tag v i j (.seed false ((σ.kit v i).seeds C' (s.2 i) j).1)); let t₁ ← asked (.tag v i j (.seed true ((σ.kit v i).accept C' (s.2 i) j)))
          pure fun b => if b then t₁ else t₀
        else pure 0
      pure (c, k) : X.Rear Tags)).support) : u.1 = c ∧ ∀ i : Fin 16, Released v i → ∀ b,
      u.2 i b = g.tag v i j (.seed b (if b then (σ.kit v i).accept C' (s.2 i) j else ((σ.kit v i).seeds C' (s.2 i) j).1)) := by
    obtain ⟨t, h₄, e⟩ := mem_fixed_bind.1 h
    obtain rfl := mem_fixed_pure.1 e
    refine ⟨rfl, fun i hi b => ?_⟩
    have e := mem_fixed_each.1 h₄ i
    rw [if_pos hi] at e
    obtain ⟨_, e₀, e⟩ := mem_fixed_bind.1 e
    obtain ⟨_, e₁, e⟩ := mem_fixed_bind.1 e
    show t i b = _
    rw [mem_fixed_pure.1 e, mem_tag.1 e₀, mem_tag.1 e₁]; cases b <;> rfl
  simp only [tags] at h
  split at h
  · obtain ⟨c, h₃, h⟩ := mem_fixed_bind.1 h
    exact ⟨fun _ => (last h).1.trans (mem_tag.1 h₃), (last h).2⟩
  · exact ⟨fun hs => absurd hs ‹_›, (last h).2⟩
theorem send_list {W : Desk X.R} {j : p.Party} {l : Listing p} {u} (h : u ∈ (fixed g.rear (Firm.send C C' (W.setting []) (values key V) j (.list l))).support) :
    u.1.1 = paddedAt C C' key g W V 0 [] j (.list l) := by
  simp only [Firm.send, secretsOf, locked, streams, tags, mem_fixed_bind, fixed_rear_lift, mem_fixed_pure, mem_padsAt, exists_eq_left] at h
  subst h
  exact add_zero _
theorem send_step {W : Desk X.R} {j : p.Party} {v : View p} {chals : List Chal} {u}
    (h : u ∈ (fixed g.rear (Firm.send C C' (W.setting chals) (values key V) j (.step v))).support) : Stepped C C' key g W V v chals j u := by
  simp only [Firm.send, locked, streams, mem_fixed_bind, mem_fixed_map, fixed_rear_lift, mem_fixed_pure, mem_padsAt, mem_secretsOf, exists_eq_left,
    mem_fixed_each] at h
  obtain ⟨lo, h₁, _, ⟨bo, h₂, rfl⟩, t, h₃, rfl⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, fun i hi => ⟨fun l hl => ?_, ?_, fun b => ?_⟩, fun hs => ?_⟩
  · funext l; exact (congrArg (_ + ·) (ite_self (c := sent v = 0 ∧ 0 < done v ∧ l ∈ v.list.signers) (0 : X.R.K))).trans (add_zero _)
  · funext l; exact (congrArg (_ + ·) (ite_self (c := Masked v l) (0 : Fp))).trans (add_zero _)
  · funext l; exact (congrArg (_ + ·) (ite_self (c := sent v < done v ∧ l ∈ keepers v.list.signers) (0 : X.R.L))).trans (add_zero _)
  · have := h₂ i
    rw [if_pos hi, mem_body] at this
    show _ + ite _ ((bo i).1 l) _ = _
    rw [if_pos ⟨hi, hl⟩, this]; rfl
  · have e := h₂ i; have e' := h₁ i
    rw [if_pos hi, mem_body] at e
    rw [if_pos hi, mem_fixed_map] at e'
    obtain ⟨_, e', e''⟩ := e'
    rw [mem_lock] at e'
    show lo i + (bo i).2 = _
    rw [e, e'', e']; rfl
  · exact (mem_tags h₃).2 i hi b
  · exact (mem_tags h₃).1 hs
end RobustTables.Sound.Requests
