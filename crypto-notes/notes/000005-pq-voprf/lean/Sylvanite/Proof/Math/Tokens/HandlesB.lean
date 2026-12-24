import Sylvanite.Proof.Math.Tokens.HandlesA
import Sylvanite.Proof.Impl.Tokens.Sha256
/-!
The steps of the machine that read or write the wallet, draw nonces, blind and finalize keep the invariant of the
handles.
-/
namespace Sylvanite.Tok.Pub
open Client Vault
variable {pd : ℕ → Bytes} {Γ Γ' : Ctx} {n wal : ℕ} {c : Config (lib pd)} {key : Option ℕ} {opened : List ℕ}
  {m : Memory} {pos : HAt pd} {a : Action ℕ ℕ HW}

theorem Ctx.Good.of {x : HCred} (h : Γ.Good x) (h1 : Γ.v.live.length ≤ Γ'.v.live.length)
    (h2 : Γ'.v.recs x.inp.nonce = Γ.v.recs x.inp.nonce) (h3 : Γ.refs ⊆ Γ'.refs)
    (h4 : Γ'.g x.inp.nonce = Γ.g x.inp.nonce) : Γ'.Good x := by
  obtain ⟨r, hr, e1, e2⟩ := h.recs
  exact ⟨h.auth, h.lt.trans_le h1, ⟨r, h3 hr, by rw [h2, h4, e1], e2⟩, h.kind, h.digest, h.ext, h4 ▸ h.out, h.ends⟩

theorem Ctx.Holds.lt {p i} (h : Γ.Holds p i) : i < Γ.v.live.length := (List.getElem?_eq_some_iff.1 h.2).1

theorem Ctx.Good.held (ok : Γ.Ok) {x : HCred} (h : Γ.Good x) : Rec.HeldOk (x.map Γ.f Γ.g).row := by
  obtain ⟨r, -, -, e⟩ := h.recs
  refine ⟨⟨h.kind, ok.f _ h.lt, h.digest, ?_, ?_⟩, h.ext, h.ends⟩
  · show x.inp.keyId.length = 32
    exact e ▸ Impl.Tok.length_sha256 r
  · show (Γ.g x.auth).length = num(digestBytes)
    rw [h.auth]; exact h.out

theorem Ctx.WOk.bytes (ok : Γ.Ok) {x : HW} (h : Γ.WOk x) :
    Rec.WalletOk (x.version, (x.held.map (Cred.map Γ.f Γ.g)).map Cred.row) := by
  refine ⟨h.top.trans_lt (by decide), by simpa using h.len, fun y hy => ?_⟩
  simp only [List.map_map, List.mem_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact (h.good z hz).held ok

theorem Ctx.WOk.dec (ok : Γ.Ok) {x : HW} (h : Γ.WOk x) :
    decWallet (Γ.enc x) = some (x.map Γ.f Γ.g) ∧ (Γ.enc x).length ≤ 2 ^ 24 := by
  unfold Ctx.enc
  split_ifs with z
  · obtain ⟨v, l⟩ := x
    obtain rfl : l = [] := h.zero z
    obtain rfl : v = 0 := z
    exact ⟨rfl, by simp⟩
  · refine ⟨?_, (Rec.length_encWallet (h.bytes ok)).trans (by decide)⟩
    have := Rec.readWallet_enc (h.bytes ok)
    simp only [decWallet, Wallet.bytes, Wallet.map] at this ⊢
    rw [this]
    simp only [Option.map, List.map_map]
    rfl

theorem swap_of_loc {old new} (h : Γ.Loc n wal c key opened (m, pos, .swapW old new)) :
    ∃ found got, Γ.Swap wal old new found got := by
  have h := h.2
  cases pos <;> simp only [Ctx.AtOk, Ext, Action.ends, false_and, reduceCtorEq, or_self, exists_false] at h
  · obtain ⟨_, _, ⟨⟩, h⟩ := h; exact ⟨_, _, h⟩
  · obtain ⟨⟨_, _, ⟨⟩, h⟩, -⟩ := h; exact ⟨_, _, h⟩
  · obtain ⟨_, _, ⟨⟩, h⟩ := h; exact ⟨_, _, h⟩

theorem enc_eq_iff (ok : Γ.Ok) {old new} (h : Γ.Loc n wal c key opened (m, pos, .swapW old new)) :
    (Γ.enc (Γ.wallets wal) = Γ.enc old ↔ Γ.wallets wal = old) ∧ (new.map Γ.f Γ.g).bytes = Γ.enc new := by
  obtain ⟨_, _, s⟩ := swap_of_loc h
  refine ⟨⟨fun e => ?_, fun e => e ▸ rfl⟩, by rw [Ctx.enc, if_neg (by have := s.pos.1; omega)]⟩
  have e' := ((ok.wal wal).1.dec ok).1.symm.trans ((congrArg decWallet e).trans (s.old_ok.dec ok).1)
  have sn := s.snap
  generalize Γ.wallets wal = cur at e' sn
  obtain ⟨v, l⟩ := cur
  obtain ⟨v', l'⟩ := old
  simp only [Wallet.map, Option.some.injEq, Wallet.mk.injEq] at e'
  obtain ⟨rfl, e'⟩ := e'
  rcases sn with h | h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h.symm
  · obtain rfl : l = [] := h
    obtain rfl : l' = [] := by simpa using e'.symm
    rfl

theorem pick_subperm (k p) (l : List HCred) : ((pick k p l).1.toList ++ (pick k p l).2).Subperm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold pick; split_ifs
    · exact (List.subperm_cons x).2 List.filter_sublist.subperm
    · exact List.perm_middle.subperm.trans ((List.subperm_cons x).2 ih)
    · exact ih.trans (List.sublist_cons_self ..).subperm

theorem loc_stop' (h : Γ.KeyInv m key) (e) : Γ.Loc n wal c key opened (stop m e) :=
  ⟨h, rfl, fun _ h => by cases h⟩

theorem loc_refund' (h : Γ.KeyInv m key) (t) {e : End ℕ ℕ} (he : ∀ x, e = .show x → Γ.Got n [x]) :
    Γ.Loc n wal c key opened (refund m t e) := ⟨h, by show (3 : ℕ) ≠ 2; decide, he⟩

theorem loc_read (hc : ConfigOk c) (ok : Γ.Ok) (h : Γ.Loc n wal c key opened (m, pos, .readW)) :
    Γ.Loc n wal c key opened (step c m pos (.wallet (Γ.wallets wal) (some (Γ.wallets wal)))) ∧
      (Γ.enc (Γ.wallets wal)).length ≤ 2 ^ 24 ∧
      (BEvent.bytes (Γ.enc (Γ.wallets wal))).typed (pos.map Γ.f Γ.g) =
        (Event.wallet (Γ.wallets wal) (some (Γ.wallets wal))).map Γ.f Γ.g Γ.enc := by
  obtain ⟨hk, h⟩ := h
  have w := (ok.wal wal).1
  have d := w.dec ok
  have ty : (BEvent.bytes (Γ.enc (Γ.wallets wal))).wallet =
      (Event.wallet (Γ.wallets wal) (some (Γ.wallets wal))).map Γ.f Γ.g Γ.enc := by
    simp only [BEvent.wallet, maxRecord, if_pos d.2, d.1, Event.map, Option.map]
  have sn : Ctx.Snap (Γ.wallets wal) (Γ.wallets wal) := .inr (.inl rfl)
  cases pos <;> simp only [Ctx.AtOk, Ext, Action.ends, false_and, reduceCtorEq, or_self, exists_false,
    true_and, Bool.false_eq_true] at h
  case takeRead p =>
    refine ⟨?_, d.2, ty⟩
    simp only [step, Event.toWallet]
    split_ifs with t
    swap; · exact loc_stop' hk _
    have sub := pick_subperm c.kind.value p (Γ.wallets wal).held
    simp only [orStop]
    cases e : (pick c.kind.value p (Γ.wallets wal).held).1 with
    | none => exact loc_stop' hk _
    | some x =>
      rw [e] at sub
      refine ⟨hk, _, _, rfl, w, sn, ⟨by simp, t⟩, .inl (by simp), ?_, by simpa using sub⟩
      have := sub.length_le; have := w.len
      simp only [List.length_append] at *; omega
  case addRead p got =>
    refine ⟨?_, d.2, ty⟩
    simp only [step, Event.toWallet]
    split_ifs with t
    swap; · exact loc_refund' hk _ fun _ h => by cases h
    refine ⟨hk, ⟨_, _, rfl, w, sn, ⟨by simp, t⟩, .inl (by simp), ?_, ?_⟩, h⟩
    · simp only [add, maxHeld, List.length_drop]; omega
    · simp only [List.nil_append, add, others]
      exact ((List.drop_sublist ..).trans (List.filter_sublist.append_right _)).subperm
  case forgetRead =>
    refine ⟨?_, d.2, ty⟩
    have := w.top
    refine ⟨hk, _, _, rfl, w, sn, ⟨?_, ?_⟩, ?_, by simp, List.nil_subperm⟩ <;>
      simp only [Option.elim, top, and_true] at * <;> omega

/-- What a write that takes place does to the holders of handles. -/
theorem hit_core (ok : Γ.Ok) {new found got} (s : Γ.Swap wal (Γ.wallets wal) new found got) (hg : Γ.Got n got) :
    ∃ loc, let Γ' : Ctx := { Γ with wallets := Function.update Γ.wallets wal new, loc := loc }
      Γ'.Ok ∧ (∀ n' ≠ n, Keeps n' Γ Γ') ∧ (∀ j i, Γ.Holds (.hdr j) i → Γ'.Holds (.hdr j) i) ∧
        (∀ x ∈ found, Γ'.Got n [x]) ∧ (∀ x, Γ.Good x → Γ'.Good x) ∧
        ∀ i, Γ.Holds (.obj n) i → i ∉ hs got → Γ'.Holds (.obj n) i := by
  classical
  obtain ⟨w, wn, wh⟩ := ok.wal wal
  have src : ∀ x ∈ found ++ new.held, Γ.Good x ∧ (Γ.Holds (.wal wal) x.inp.nonce ∨
      Γ.Holds (.obj n) x.inp.nonce ∧ x ∈ got) := fun x hx => by
    rcases List.mem_append.1 (s.sub.subset hx) with h | h
    · exact ⟨w.good x h, .inl (wh x h)⟩
    · exact ⟨(hg.2 x h).1, .inr ⟨(hg.2 x h).2, h⟩⟩
  have nd : (hs (found ++ new.held)).Nodup := by
    have : (hs ((Γ.wallets wal).held ++ got)).Nodup := by
      rw [hs, List.map_append, List.nodup_append]
      refine ⟨wn, hg.1, fun i hi j hj e => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
      have := (wh x hx).1.symm.trans (e ▸ (hg.2 y hy).2.1)
      cases this
    obtain ⟨l, p, sb⟩ := s.sub
    exact (p.map _).nodup_iff.1 ((sb.map _).nodup this)
  rw [hs, List.map_append, List.nodup_append] at nd
  let loc : ℕ → Place := fun i => if i ∈ hs new.held then .wal wal else if i ∈ hs found then .obj n else Γ.loc i
  have stay : ∀ p i, Γ.Holds p i → p ≠ .wal wal → (p = .obj n → i ∉ hs got) → loc i = p := fun p i h h1 h2 => by
    have : ∀ x ∈ found ++ new.held, x.inp.nonce ≠ i := fun x hx e => by
      rcases (src x hx).2 with h' | ⟨h', hm⟩
      · exact h1 (h.1.symm.trans (e ▸ h'.1))
      · exact h2 (h.1.symm.trans (e ▸ h'.1)) (e ▸ List.mem_map_of_mem hm)
    simp only [loc]
    rw [if_neg, if_neg, h.1] <;> intro hi <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 hi
    exacts [this x (List.mem_append_left _ hx) e, this x (List.mem_append_right _ hx) e]
  have live : ∀ x ∈ found ++ new.held, Γ.v.live[x.inp.nonce]? = some true := fun x hx =>
    (src x hx).2.elim (·.2) (·.1.2)
  refine ⟨loc, ?_⟩
  intro Γ'
  have gd : ∀ x, Γ.Good x → Γ'.Good x := fun x h => h.of le_rfl rfl (fun _ h => h) rfl
  refine ⟨⟨ok.len, ok.f, ok.ν, ok.recs, fun u => ?_⟩, fun n' hn => ⟨fun x h => ⟨gd x h, rfl, rfl⟩,
    fun i h => ⟨⟨stay _ i h (by simp) (by simp [hn]), h.2⟩, rfl, rfl, rfl⟩, List.prefix_rfl, fun _ h => h, List.prefix_rfl,
    fun u old sn => ?_⟩, fun j i h => ⟨stay _ i h (by simp) (by simp), h.2⟩, fun x hx => ?_, gd,
    fun i h hi => ⟨stay _ i h (by simp) fun _ => hi, h.2⟩⟩
  · by_cases e : u = wal
    · subst e
      simp only [Γ', Function.update_self]
      refine ⟨⟨s.pos.2, s.len, fun z => by have := s.pos.1; omega,
        fun x hx => gd x (src x (List.mem_append_right _ hx)).1⟩, nd.2.1,
        fun x hx => ⟨if_pos (List.mem_map_of_mem hx), live x (List.mem_append_right _ hx)⟩⟩
    · simp only [Γ', Function.update_of_ne e]
      obtain ⟨a1, a2, a3⟩ := ok.wal u
      exact ⟨⟨a1.top, a1.len, a1.zero, fun x hx => gd x (a1.good x hx)⟩, a2,
        fun x hx => ⟨stay _ _ (a3 x hx) (by simp [e]) (by simp), (a3 x hx).2⟩⟩
  · by_cases e : u = wal
    · subst e
      simp only [Γ', Function.update_self]
      have := w.top
      have := s.pos.2
      rcases s.up with h | h
      · rcases sn with h' | rfl | h'
        · exact .inl (h'.trans h)
        · exact .inl h
        · omega
      · exact .inr (.inr h)
    · simpa only [Γ', Function.update_of_ne e] using sn
  · refine ⟨by simp, fun y hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    refine ⟨gd _ (src y (List.mem_append_left _ hx)).1, ?_, live y (List.mem_append_left _ hx)⟩
    simp only [Γ', loc]
    rw [if_neg fun hi => nd.2.2 _ (List.mem_map_of_mem hx) _ hi rfl, if_pos (List.mem_map_of_mem hx)]

theorem loc_hit (hc : ConfigOk c) (ok : Γ.Ok) {new}
    (h : Γ.Loc n wal c key opened (m, pos, .swapW (Γ.wallets wal) new)) :
    ∃ loc, let Γ' : Ctx := { Γ with wallets := Function.update Γ.wallets wal new, loc := loc }
      Γ'.Ok ∧ (∀ n' ≠ n, Keeps n' Γ Γ') ∧ (∀ j i, Γ.Holds (.hdr j) i → Γ'.Holds (.hdr j) i) ∧
        Γ'.Loc n wal c key opened (step c m pos (.flag true)) := by
  obtain ⟨hk, h⟩ := h
  have nil : Γ.Got n [] := ⟨by simp, by simp⟩
  cases pos <;> simp only [Ctx.AtOk, Ext, Action.ends, false_and, reduceCtorEq, or_self, exists_false,
    Bool.false_eq_true] at h
  case takeSwap x =>
    obtain ⟨_, _, ⟨⟩, s⟩ := h
    obtain ⟨loc, h1, h2, h3, h4, -⟩ := hit_core ok s nil
    exact ⟨loc, h1, h2, h3, hk, rfl, fun y e => by cases e; exact h4 _ (by simp)⟩
  case addSwap p got =>
    obtain ⟨⟨_, _, ⟨⟩, s⟩, hg⟩ := h
    obtain ⟨loc, h1, h2, h3, -⟩ := hit_core ok s hg
    exact ⟨loc, h1, h2, h3, loc_refund' (by exact hk) _ nofun⟩
  case forgetSwap =>
    obtain ⟨_, _, ⟨⟩, s⟩ := h
    obtain ⟨loc, h1, h2, h3, -⟩ := hit_core ok s nil
    exact ⟨loc, h1, h2, h3, hk, rfl, fun _ e => by cases e⟩

theorem close_ok (ok : Γ.Ok) {j i} (h : Γ.Holds (.hdr j) i) :
    let Γ' : Ctx := { Γ with v := Γ.v.close i }
    Γ'.Ok ∧ (∀ n, Keeps n Γ Γ') ∧ ∀ j' ≠ j, ∀ i', Γ.Holds (.hdr j') i' → Γ'.Holds (.hdr j') i' := by
  intro Γ'
  have gd : ∀ x, Γ.Good x → Γ'.Good x := fun x h => h.of (by simp [Γ', V.close]) rfl (fun _ h => h) rfl
  have st : ∀ p i', Γ.Holds p i' → p ≠ .hdr j → Γ'.Holds p i' := fun p i' h' hp => ⟨h'.1, by
    have : i ≠ i' := fun e => hp (h'.1.symm.trans (e ▸ h.1))
    simp only [Γ', V.close, List.getElem?_set_ne this, h'.2]⟩
  refine ⟨⟨by simp [Γ', V.close, ok.len], by simpa [Γ', V.close] using ok.f, fun i' hi => ?_,
    by simpa [Γ', V.close] using ok.recs, fun u => ?_⟩, fun n => ⟨fun x h => ⟨gd x h, rfl, rfl⟩,
    fun i h => ⟨st _ i h (by simp), rfl, rfl, rfl⟩, List.prefix_rfl, fun _ h => h, List.prefix_rfl, fun _ _ h => h⟩,
    fun j' hj i' h' => st _ _ h' (by simpa using hj)⟩
  · have : i ≠ i' := by
      rintro rfl
      simp [Γ', V.close, List.getElem?_set_self h.lt] at hi
    simp only [Γ', V.close, List.getElem?_set_ne this, List.getD_eq_getElem?_getD] at hi ⊢
    exact List.getD_eq_getElem?_getD ▸ ok.ν i' hi
  · obtain ⟨a1, a2, a3⟩ := ok.wal u
    exact ⟨⟨a1.top, a1.len, a1.zero, fun x hx => gd x (a1.good x hx)⟩, a2, fun x hx => st _ _ (a3 x hx) (by simp)⟩

theorem move_ok (ok : Γ.Ok) {i} (h : Γ.Holds (.obj n) i) (j : ℕ) :
    let Γ' : Ctx := { Γ with loc := Function.update Γ.loc i (.hdr j) }
    Γ'.Ok ∧ (∀ n' ≠ n, Keeps n' Γ Γ') ∧ Γ'.Holds (.hdr j) i ∧ ∀ j' i', Γ.Holds (.hdr j') i' → Γ'.Holds (.hdr j') i' := by
  intro Γ'
  have gd : ∀ x, Γ.Good x → Γ'.Good x := fun x h => h.of le_rfl rfl (fun _ h => h) rfl
  have st : ∀ p i', Γ.Holds p i' → p ≠ .obj n → Γ'.Holds p i' := fun p i' h' hp => ⟨by
    have : i' ≠ i := fun e => hp (h'.1.symm.trans (e ▸ h.1))
    simp only [Γ', Function.update_of_ne this, h'.1], h'.2⟩
  refine ⟨⟨ok.len, ok.f, ok.ν, ok.recs, fun u => ?_⟩, fun n' hn => ⟨fun x h => ⟨gd x h, rfl, rfl⟩,
    fun i h => ⟨st _ i h (by simpa using hn), rfl, rfl, rfl⟩, List.prefix_rfl, fun _ h => h, List.prefix_rfl, fun _ _ h => h⟩,
    ⟨by simp [Γ'], h.2⟩, fun j' i' h' => st _ _ h' (by simp)⟩
  obtain ⟨a1, a2, a3⟩ := ok.wal u
  exact ⟨⟨a1.top, a1.len, a1.zero, fun x hx => gd x (a1.good x hx)⟩, a2, fun x hx => st _ _ (a3 x hx) (by simp)⟩

theorem count_bounds (hc : ConfigOk c) : 1 ≤ c.count ∧ c.count ≤ 16 := by
  have := hc.batch
  unfold Config.count; split_ifs <;> omega

theorem loc_alloc (hc : ConfigOk c) (ok : Γ.Ok) {k} (h : Γ.Loc n wal c key opened (m, pos, .random k))
    (l : List Bytes) (hl : l.length = k) (h32 : ∀ x ∈ l, x.length = 32) :
    ∃ f loc, let Γ' : Ctx := { Γ with
        v := { Γ.v with ν := Γ.v.ν ++ l, live := Γ.v.live ++ List.replicate k true }, f := f, loc := loc }
      Γ'.Ok ∧ (∀ n', Keeps n' Γ Γ') ∧ (∀ j i, Γ.Holds (.hdr j) i → Γ'.Holds (.hdr j) i) ∧
        (List.range' Γ.v.live.length k).map f = l ∧ k ≤ 496 ∧ (∃ p e, pos = .nonces p e) ∧
        Γ'.Loc n wal c key opened (step c m pos (.nonces (List.range' Γ.v.live.length k))) := by
  obtain ⟨hk, h⟩ := h
  cases pos <;> simp only [Ctx.AtOk, Ext, Action.ends, false_and, reduceCtorEq, or_self, exists_false,
    Bool.false_eq_true, Action.random.injEq] at h
  rename_i p e
  obtain ⟨hk0, hp, rfl, hm, he⟩ := h
  refine ⟨fun i => if i < Γ.v.live.length then Γ.f i else l.getD (i - Γ.v.live.length) zero,
    fun i => if i < Γ.v.live.length then Γ.loc i else .obj n, ?_⟩
  intro Γ'
  have gd : ∀ x, Γ.Good x → Γ'.Good x := fun x h => h.of (by simp [Γ']) rfl (fun _ h => h) rfl
  have st : ∀ q i, Γ.Holds q i → Γ'.Holds q i := fun q i h =>
    ⟨(if_pos h.lt).trans h.1, (List.getElem?_append_left h.lt).trans h.2⟩
  have cb := count_bounds hc
  have kb := kinds_bounds _ hc.kind
  refine ⟨⟨by simp [Γ', ok.len, hl], fun i hi => ?_, fun i hi => ?_, fun i hi => ok.recs i (by simp [Γ'] at hi; omega),
    fun u => ?_⟩, fun n' => ⟨fun x h => ⟨gd x h, if_pos h.lt, rfl⟩, fun i h => ⟨st _ i h, rfl, if_pos h.lt, rfl⟩,
    List.prefix_rfl, fun _ h => h, List.prefix_rfl, fun _ _ h => h⟩, fun j i h => st _ i h, ?_,
    by have := Nat.mul_le_mul kb.2.2.1 cb.2; omega, ⟨p, e, rfl⟩, ?_⟩
  · simp only [Γ', List.length_append, List.length_replicate] at hi ⊢
    split_ifs with z
    · exact ok.f i z
    · rw [List.getD_eq_getElem _ _ (by omega)]; exact h32 _ (List.getElem_mem _)
  · simp only [Γ'] at hi ⊢
    split_ifs with z
    · rw [List.getElem?_append_left z] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (ok.len ▸ z), ← List.getD_eq_getElem?_getD]
      exact ok.ν i hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ok.len]; omega), ok.len,
        List.getD_eq_getElem?_getD]
  · obtain ⟨a1, a2, a3⟩ := ok.wal u
    exact ⟨⟨a1.top, a1.len, a1.zero, fun x hx => gd x (a1.good x hx)⟩, a2, fun x hx => st _ _ (a3 x hx)⟩
  · refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp [List.getElem?_eq_getElem h2]
  · obtain ⟨k', -, -, hr⟩ := hk (by show m.loaded ≠ []; rw [hm]; exact he.1)
    simp only [step, List.length_range', hk0, if_true]
    refine ⟨hk, rfl, hp, hm, he, ⟨by simp, List.nodup_range', fun i hi => ?_, hm ▸ hr, by simp, fun i hi => ?_,
      by simp, by simp, he.2⟩, rfl, cb.1⟩
    · have := List.mem_range'_1.1 hi
      refine ⟨if_neg (by omega), ?_⟩
      simp only [Γ']
      rw [List.getElem?_append_right this.1, List.getElem?_replicate, if_pos (by omega)]
    · exact ok.recs i (List.mem_range'_1.1 (List.mem_of_mem_drop hi)).1

theorem mem_inputs {p e ns i} {x : Inp ℕ} (h : x ∈ inputs c p e ns i) : ∃ y ∈ ns, x = inp c p e y := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact ⟨y, List.mem_of_mem_drop (List.mem_of_mem_take hy), rfl⟩

theorem loc_blind (_hc : ConfigOk c) (ok : Γ.Ok) {xs tag} (h : Γ.Loc n wal c key opened (m, pos, .blind xs tag))
    : ∃ k ref, key = some k ∧ Γ.v.refs.getD k none = some ref ∧ (∀ x ∈ xs, x.nonce < Γ.v.live.length) ∧
      xs.map Γ.v.real = (xs.map (Inp.map Γ.f)).map Inp.bytes ∧ ∀ al b,
      let Γ' : Ctx := { Γ with v := { Γ.v with sess := Γ.v.sess ++ [⟨ref, tag, xs, al⟩] } }
      Γ'.Loc n wal c key (opened ++ [Γ.v.sess.length]) (step c m pos (.bytes b)) ∧
        (BEvent.bytes b).typed (pos.map Γ.f Γ.g) = .bytes b := by
  obtain ⟨hk, h⟩ := h
  cases pos <;> simp only [Ctx.AtOk, Ext, Action.ends, false_and, reduceCtorEq, or_self, exists_false,
    Bool.false_eq_true, Action.blind.injEq] at h
  rename_i p e ns reqs
  obtain ⟨⟨rfl, rfl⟩, hp, hm, he, B, ho, hr⟩ := h
  obtain ⟨k, rfl, h1, -⟩ := id hk (by show m.loaded ≠ []; rw [hm]; exact he.1)
  refine ⟨k, e.key, rfl, by rw [List.getD_eq_getElem?_getD, h1]; exact congrArg some hm, fun x hx => ?_, ?_,
    fun al b => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_inputs hx; exact (B.own y hy).lt
  · rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_inputs hx
    exact congrArg (inpBytes _) (ok.ν y (B.own y hy).2)
  intro Γ'
  refine ⟨?_, rfl⟩
  have B' : Γ'.Batch n c p e ns 0 (opened ++ [Γ.v.sess.length]) := by
    refine ⟨B.len, B.nodup, B.own, B.ref, by simp, B.fresh, by simp; omega, fun t j ht => ?_, B.na⟩
    by_cases z : t < opened.length
    · rw [List.getElem?_append_left z] at ht
      obtain ⟨al', h'⟩ := B.sess t j ht
      exact ⟨al', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h').1).trans h'⟩
    · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 ht
      obtain rfl : t = opened.length := by simp at h1; omega
      obtain rfl : Γ.v.sess.length = j := by simpa using h2
      exact ⟨al, by simp [Γ', ho]⟩
  simp only [step, Event.toBytes]
  split_ifs
  · simp only [orStop, blinded]
    split_ifs with z
    · exact ⟨hk, rfl, hp, hm, he, B', by simp [ho], z⟩
    all_goals exact ⟨hk, trivial, hp, B'⟩
  · exact loc_stop' (by exact hk) _

theorem zip_take {α β} (f : α → α → β) (l : List α) (k : ℕ) :
    List.zipWith f l (l.take k) = (l.take k).map fun h => f h h := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => cases k <;> simp [ih]

theorem find_zip (φ : ℕ → Inp ℕ) (hφ : ∀ h, (φ h).nonce = h) (g : ℕ → Bytes) (l : List ℕ) (nd : l.Nodup)
    (ys : List Bytes) (hl : ys.length = l.length) :
    l.map (fun h => (((l.map φ).zip ys).find? (·.1.nonce = h)).elim (g h) Prod.snd) = ys := by
  induction l generalizing ys with
  | nil => simpa using hl
  | cons a l ih =>
    obtain _ | ⟨y, ys⟩ := ys
    · simp at hl
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.find?_cons_of_pos (by simp [hφ])]
    refine congrArg (y :: ·) ((List.map_congr_left fun h hh => ?_).trans (ih h2 ys (by simpa using hl)))
    rw [List.find?_cons_of_neg (by simp only [hφ, decide_eq_true_eq]; rintro rfl; exact h1 hh)]

theorem loc_finalize (hc : ConfigOk c) (ok : Γ.Ok) {r j rest}
    (h : Γ.Loc n wal c key (j :: rest) (m, pos, .finalize r)) :
    ∃ s p e ns au parts i, Γ.v.sess[j]? = some s ∧ pos = .finalize p e ns au parts i ∧ ∀ (ys : List Bytes) (rej : ℕ),
      ∃ g, let Γ' : Ctx := { Γ with v := { Γ.v with recs := Γ.v.note s ys, rej := rej }, g := g }
        Γ'.Ok ∧ (∀ n' ≠ n, Keeps n' Γ Γ') ∧ (∀ x, Γ.Good x → Γ'.Good x ∧ g x.inp.nonce = Γ.g x.inp.nonce) ∧
        ((∀ y ∈ ys, y.length = num(digestBytes)) → ys.length = c.kind.outputs →
          let hs := (ns.drop au.length).take c.kind.outputs
          Γ'.Loc n wal c key rest (step c m pos (.outputs hs)) ∧
            step c m (pos.map Γ.f Γ.g) (.outputs ys) = Γ'.real (step c m pos (.outputs hs))) := by
  obtain ⟨hk, h⟩ := h
  cases pos <;> simp only [Ctx.AtOk, Ext, Action.ends, false_and, reduceCtorEq, or_self, exists_false,
    Bool.false_eq_true] at h
  rename_i p e ns au parts i
  obtain ⟨-, hp, rfl, B⟩ := h
  obtain ⟨al, hs0⟩ := B.sess 0 j rfl
  refine ⟨_, p, e, ns, _, parts, i, hs0, rfl, fun ys rej => ?_⟩
  rw [Nat.add_zero]
  have cnt : (i + 1) * c.kind.outputs ≤ ns.length := by
    have := B.count
    rw [B.len, mul_comm]; exact Nat.mul_le_mul_left _ (by simp at this; omega)
  rw [Nat.succ_mul] at cnt
  have tl : (ns.take (i * c.kind.outputs)).length = i * c.kind.outputs := by rw [List.length_take]; omega
  rw [tl]
  set L := (ns.drop (i * c.kind.outputs)).take c.kind.outputs with hL
  have Ll : L.length = c.kind.outputs := by rw [hL, List.length_take, List.length_drop]; omega
  have Lm : ∀ h ∈ L, h ∈ ns ∧ Γ.v.recs h = none := fun h hh =>
    ⟨List.mem_of_mem_drop (List.mem_of_mem_take hh), B.fresh h (List.mem_of_mem_take hh)⟩
  have Ln : L.Nodup := ((List.take_sublist ..).trans (List.drop_sublist ..)).nodup B.nodup
  let fd : ℕ → Option (Inp ℕ × Bytes) := fun h => ((L.map (inp c p e)).zip ys).find? (·.1.nonce = h)
  have fs : ∀ h q, fd h = some q → h ∈ L ∧ q.1 = inp c p e h ∧ q.2 ∈ ys := fun h q hq => by
    have h1 := List.of_mem_zip (List.mem_of_find?_eq_some hq)
    have h2 := List.find?_some hq
    obtain ⟨y, hy, e'⟩ := List.mem_map.1 h1.1
    obtain rfl : y = h := by simpa [← e', inp] using h2
    exact ⟨hy, e'.symm, h1.2⟩
  refine ⟨fun h => (fd h).elim (Γ.g h) Prod.snd, ?_⟩
  intro Γ'
  have rc : ∀ h, Γ'.v.recs h = (fd h).elim (Γ.v.recs h) fun q => some ⟨e.key, p.ext, q.1, q.2⟩ := fun h => by
    simp only [Γ', V.note, fd, inputs, ← hL]
    split <;> rename_i hq <;> rw [hq] <;> rfl
  have out : ∀ h, h ∉ L → Γ'.v.recs h = Γ.v.recs h ∧ Γ'.g h = Γ.g h := fun h hh => by
    have : fd h = none := Option.eq_none_iff_forall_ne_some.2 fun q hq => hh (fs h q hq).1
    rw [rc]; simp [Γ', this]
  have gd : ∀ x, Γ.Good x → Γ'.Good x ∧ Γ'.g x.inp.nonce = Γ.g x.inp.nonce := fun x h => by
    have := out x.inp.nonce fun hh => by
      obtain ⟨_, -, e', -⟩ := h.recs
      rw [(Lm _ hh).2] at e'; cases e'
    exact ⟨h.of le_rfl this.1 (fun _ h => h) this.2, this.2⟩
  refine ⟨⟨ok.len, ok.f, ok.ν, fun u hu => ?_, fun u => ?_⟩, fun n' hn => ⟨fun x h => ⟨(gd x h).1, rfl, (gd x h).2⟩,
    fun u h => ?_, List.prefix_rfl, fun _ h => h, List.prefix_rfl, fun _ _ h => h⟩, gd, fun h48 hy => ?_⟩
  · exact (out u fun hh => absurd (B.own u (Lm u hh).1).lt (not_lt.2 hu)).1.trans (ok.recs u hu)
  · obtain ⟨a1, a2, a3⟩ := ok.wal u
    exact ⟨⟨a1.top, a1.len, a1.zero, fun x hx => (gd x (a1.good x hx)).1⟩, a2, a3⟩
  · have := out u fun hh => hn (Place.obj.inj (h.1.symm.trans (B.own u (Lm u hh).1).1))
    exact ⟨h, this.1, rfl, this.2⟩
  have mp : L.map Γ'.g = ys := find_zip (inp c p e) (fun _ => rfl) Γ.g L Ln ys (hy.trans Ll.symm)
  have ta : ns.take (i * c.kind.outputs) ++ L = ns.take ((i + 1) * c.kind.outputs) := by
    rw [Nat.succ_mul, List.take_add]
  have sg : ∀ h ∈ ns.take ((i + 1) * c.kind.outputs), Γ'.Good ⟨inp c p e h, h, p.ext, p.till⟩ := fun h hh => by
    rcases List.mem_append.1 (ta ▸ hh) with hh | hh
    · exact (gd _ (B.signed h hh)).1
    · obtain ⟨q, hq⟩ : ∃ q, fd h = some q := by
        refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ?_)
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hh
        exact ⟨((L.map (inp c p e)).zip ys)[t]'(by simp; omega), List.getElem_mem _, by simp [inp]⟩
      have q' := fs h q hq
      have eg : Γ'.g h = q.2 := by simp [Γ', hq]
      refine ⟨rfl, (B.own h (Lm h hh).1).lt, ⟨e.key, B.ref, ?_, rfl⟩, (kinds_bounds _ hc.kind).1, hp.1, hp.2.1, ?_, hp.2.2⟩
      · show Γ'.v.recs h = some ⟨e.key, p.ext, inp c p e h, Γ'.g h⟩
        rw [rc, hq, eg, ← q'.2.1]; rfl
      · show (Γ'.g h).length = num(digestBytes)
        rw [eg]; exact h48 _ q'.2.2
  refine ⟨?_, ?_⟩
  · simp only [step, Ll, ne_eq, not_true, if_false, ta]
    split_ifs
    · refine ⟨hk, ⟨_, rfl⟩, hp, rfl, B.len, B.nodup, B.own, B.ref, sg, fun h hh => ?_,
        by have := B.count; simp at this; omega, fun t j' ht => ?_, B.na⟩
      · rw [Nat.succ_mul, ← List.drop_drop] at hh
        refine (out h fun hl => ?_).1.trans (B.fresh h (List.mem_of_mem_drop hh))
        have nd := (List.drop_sublist (i * c.kind.outputs) ns).nodup B.nodup
        rw [← List.take_append_drop c.kind.outputs (ns.drop _), List.nodup_append] at nd
        exact nd.2.2 h hl h hh rfl
      · have := B.sess (t + 1) j' ht
        rwa [show i + (t + 1) = i + 1 + t by omega] at this
    · refine ⟨hk, rfl, ?_, fun x hx => ?_⟩
      · rw [signed, zip_take, hs, List.map_map]
        simpa [Function.comp_def, inp] using (List.take_sublist ..).nodup B.nodup
      · rw [signed, zip_take] at hx
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
        exact ⟨sg h hh, B.own h (List.mem_of_mem_take hh)⟩
  · rw [Ctx.real, map_step]
    simp only [At.map, Event.map, mp]
    congr 2
    exact List.map_congr_left fun h hh => (gd _ (B.signed h hh)).2.symm

end Sylvanite.Tok.Pub
