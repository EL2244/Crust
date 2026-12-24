import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Impl.ReduceTable
import Sylvanite.Proof.Impl.ProtoServe
import Sylvanite.Proof.Math.Cost.CacheWire
import Sylvanite.Proof.Math.Cost.DriveRule
import Sylvanite.Proof.Leak.Bound.HintsTrie
/-! The steps of code/reduce/src/cache.rs. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Function

namespace Sylvanite.Impl.Cache
open Cost Final Scheme Layer Trie Table
open Seeding (induced WOQ WOR)
open Leak.Bound (All vals vals_find vals_ins)
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {cx : params_ctx.Ctx}

variable (T cx) in
/-- What the layer needs of the core, under every hash function. -/
structure Core where
  KR : keygen.Key → (C.suite N).ClientKey → Prop
  id : cx.s.id.bv = BitVec.ofNat 8 C.id
  kid : ∀ key ck, KR key ck → digestV key.kid = ck.kid
  words : wire.ct_words cx ⦃ r => r.val = P.ctWords ∧ r.val ≤ 2 ^ 19 ⦄
  load : ∀ O b, @cache.load (Hasher.oracle O) cx b ⦃ r => (∀ key, r = some key → ∃ ck, KR key ck) ∧
    ∀ pk π A, bytesV b.val = T.W.pk (pk, π) →
      (C.suite N).H.toA (induced (T.β.typedFn O) (.inl (.expA pk.seed))) = some A →
      ∃ key, r = some key ∧ KR key ⟨induced (T.β.typedFn O) (.inl (.kid pk π)), ⟨pk.mat, A⟩⟩ ⦄
  verify : ∀ O key ck info req, KR key ck → @server.verify_request (Hasher.oracle O) cx key info req
    ⦃ r => accepts T O ck (bytesV info.val) (bytesV req.val) = PMF.pure r.isSome ⦄

variable (K : Core T cx)

structure Held (h : cache.Held) (ck : (C.suite N).ClientKey) (pk : Bytes) (c : Final.Cache) : Prop where
  key : K.KR h.key ck
  pub : str h.pk = pk
  len : pk.length ≤ 2 ^ 24
  ok : Ok h.seen
  seen : ∀ info ct, ct.length = 8 * P.ctWords → (lookB h.seen (ct ++ info)).map str = c.lookup (info, ct)
  small : All (fun v => v.val.length ≤ 16777216) (vals h.seen)

theorem Held.short {K : Core T cx} {h ck pk c} (hh : Held K h ck pk c) (k v) (e : lookB h.seen k = some v) :
    (str v).length ≤ 2 ^ 24 := by
  have := vals_find hh.small (toU k) 0
  rw [show Trie.find h.seen (toU k) 0 = some v from e] at this
  rw [str, length_bytesV]; exact this

/-- The answer with strings `a`, `b` and verdict `ok`. -/
abbrev rep (a b : Option Bytes) (ok : Bool) : Reply := ⟨[0], a, b, none, ok⟩

/-- The action returns `m`. -/
def Returns (a : act.Act) (m : List Bytes) : Prop := ∃ m', a = .Return m' ∧ ofMsg m' = m

theorem answer_spec (a b : Option V) (ok : Bool) :
    cache.answer a b ok ⦃ r => Returns r (rep (a.map str) (b.map str) ok).enc ⦄ := by
  unfold cache.answer
  step as ⟨l, hl⟩
  step as ⟨m, hm⟩
  refine ⟨m, rfl, ?_⟩
  rw [hm, reply_enc]; simp [str, hl, bytesV]

abbrev stepO (O : Bytes → Block) := @cache.step (Hasher.oracle O)

theorem get_str {m : RMsg} {l : List Bytes} (h : ofMsg m = l) (i : ℕ) (hi : i < m.val.length) :
    str m.val[i] = l.getD i [] := by subst h; simp [ofMsg, str, hi]

theorem len_msg {m : RMsg} {l : List Bytes} (h : ofMsg m = l) : m.val.length = l.length := by
  subst h; simp [ofMsg]

theorem step_echo (O s m w) : stepO O cx s 8#u8 m w ⦃ r => r.1 = s ∧ Returns r.2 (ofMsg m) ⦄ := by
  simp [stepO, cache.step, Returns]

theorem step_end (O s m w) : stepO O cx s 255#u8 m w ⦃ r => r.1 = s ∧ Returns r.2 [] ⦄ := by
  simp [stepO, cache.step, Returns, ofMsg]

theorem step_adv {O s op m w p} (h1 : op ≠ 255#u8) (h2 : op ≠ 8#u8)
    (h : WP.spec (@cache.advance (Hasher.oracle O) cx s op m) p) : WP.spec (stepO O cx s op m w) p := by
  simpa [stepO, cache.step, h1, h2] using h

theorem step_dead (O op m w) (h1 : op ≠ 255#u8) (h2 : op ≠ 8#u8) :
    stepO O cx .Dead op m w ⦃ r => r.1 = .Dead ∧ Returns r.2 (rep none none false).enc ⦄ := by
  refine step_adv h1 h2 ?_
  unfold cache.advance
  dsimp only
  step with answer_spec as ⟨a, ha⟩
  exact ha

theorem step_start (O) {m : RMsg} {pk} (hm : ofMsg m = [pk]) (hl : pk.length ≤ 2 ^ 24) (w) :
    stepO O cx .Fresh 0#u8 m w ⦃ r =>
      ((r.1 = .Dead ∧ Returns r.2 (rep none none false).enc) ∨ ∃ h ck, r.1 = .Ready h ∧ Held K h ck pk [] ∧
        Returns r.2 (rep (some pk) (some (kref C ck.kid)) false).enc) ∧
      ∀ pk' π A, pk = T.W.pk (pk', π) →
        (C.suite N).H.toA (induced (T.β.typedFn O) (.inl (.expA pk'.seed))) = some A →
        ∃ h, r.1 = .Ready h ∧ Held K h ⟨induced (T.β.typedFn O) (.inl (.kid pk' π)), ⟨pk'.mat, A⟩⟩ pk [] ∧
          Returns r.2 (rep (some pk) (some (kref C (induced (T.β.typedFn O) (.inl (.kid pk' π))))) false).enc ⦄ := by
  refine step_adv (by decide) (by decide) ?_
  have l := len_msg hm
  unfold cache.advance
  dsimp only
  step as ⟨v, hv⟩
  have ev : bytesV v.deref.val = pk := by rw [dval, hv]; exact get_str hm 0 _
  unfold cache.start
  have hload := K.load O
  step with hload as ⟨o, h1, h2⟩
  rcases o with _ | key
  · step with answer_spec as ⟨a, ha⟩
    refine ⟨.inl ha, fun pk' π A e eA => ?_⟩
    obtain ⟨_, x, -⟩ := h2 pk' π A (ev.trans e) eA
    cases x
  step as ⟨k0, hk0⟩
  step as ⟨s, hs⟩
  step with words_to_bytes_spec' as ⟨k1, hk1⟩
  step with to_vec_gen core.clone.CloneU8 (fun _ => rfl) as ⟨v1, hv1⟩
  step with answer_spec as ⟨a, ha⟩
  have e1 : str v1 = pk := by rw [str, hv1, ev]
  have all : ∀ ck, K.KR key ck → Held K ⟨key, v1, .Empty⟩ ck pk [] ∧
      Returns a (rep (some pk) (some (kref C ck.kid)) false).enc := fun ck hk => by
    have e2 : str k1 = kref C ck.kid := by
      unfold kref
      rw [str, hk1, hk0, hs, ← K.id, ← K.kid _ _ hk, encD, ← wordsV_digest]; simp [bytesV]
    exact ⟨⟨hk, e1, hl, trivial, fun _ _ _ => rfl, All.nil _⟩, by simpa [e1, e2] using ha⟩
  refine ⟨.inr ?_, fun pk' π A e eA => ?_⟩
  · obtain ⟨ck, hk⟩ := h1 key rfl
    exact ⟨_, ck, rfl, all ck hk⟩
  · obtain ⟨_, ⟨⟩, hk⟩ := h2 pk' π A (ev.trans e) eA
    exact ⟨_, rfl, all _ hk⟩

variable {K} {h : cache.Held} {ck pk c}

theorem step_checking (O) (m w) : stepO O cx (.Checking h) 0#u8 m w ⦃ r =>
    r.1 = .Ready h ∧ Returns r.2 (rep none none !(ofMsg m).isEmpty).enc ⦄ := by
  refine step_adv (by decide) (by decide) ?_
  unfold cache.advance
  dsimp only
  step with answer_spec as ⟨a, ha⟩
  have : decide (m.len > 0#usize) = !(ofMsg m).isEmpty := by
    have l := len_msg (m := m) rfl
    rcases e : ofMsg m with _ | _ <;> rw [e] at l
    · exact decide_eq_false (by scalar_tac)
    · exact decide_eq_true (by simp at l; scalar_tac)
  exact this ▸ ha

theorem step_waiting (hh : Held K h ck pk c) (O) (k : V) {info ct} (hk : str k = ct ++ info)
    (hc : ct.length = 8 * P.ctWords) (m w) (hm : ∀ b ∈ ofMsg m, b.length ≤ 2 ^ 24) :
    stepO O cx (.Waiting h k) 0#u8 m w ⦃ r => ∃ h', r.1 = .Ready h' ∧
      Held K h' ck pk (((ofMsg m).head?.map fun y => ((info, ct), y)).toList ++ c) ∧
      Returns r.2 (rep (ofMsg m).head? none false).enc ⦄ := by
  refine step_adv (by decide) (by decide) ?_
  unfold cache.advance
  dsimp only
  unfold cache.answered
  dsimp only
  split
  · have : ofMsg m = [] := by rw [← List.length_eq_zero_iff, ← len_msg rfl]; scalar_tac
    step with answer_spec as ⟨a, ha⟩
    rw [this]; exact ⟨_, rfl, hh, ha⟩
  have l : 0 < m.val.length := by scalar_tac
  step as ⟨v, hv⟩
  have ev : (ofMsg m).head? = some (str v) := by
    rw [hv, get_str rfl, List.head?_eq_getElem?, List.getElem?_eq_getElem (by rwa [← len_msg rfl])]
    simp [List.getD, List.getElem?_eq_getElem (show 0 < (ofMsg m).length by rwa [← len_msg rfl])]
  rw [clone_u8, bind_tc_ok]
  have lv : v.val.length ≤ 16777216 := by simpa [str] using hm _ (List.mem_of_mem_head? ev)
  have hset : trie.set h.seen k v ⦃ r => Ok r ∧ (∀ y, lookB r y = if y = bytesV k.val then some v else lookB h.seen y) ∧
      All (fun v => v.val.length ≤ 16777216) (vals r) ⦄ := by
    obtain ⟨r, e, x⟩ := WP.spec_imp_exists (setB _ k v hh.ok)
    rw [e, WP.spec_ok]
    exact ⟨x.1, x.2, Leak.of_spec (set_eq h.seen k v) e ▸
      vals_ins (R := fun v : V => v.val.length ≤ 16777216) k lv hh.small 0⟩
  step with hset as ⟨t, t1, t2, t3⟩
  step with answer_spec as ⟨a, ha⟩
  rw [ev]
  refine ⟨_, rfl, ⟨hh.key, hh.pub, hh.len, t1, fun i x hx => ?_, t3⟩, ha⟩
  · rw [t2, show bytesV k.val = ct ++ info from hk]
    simp only [Option.map_some, Option.toList_some, List.singleton_append, List.lookup_cons]
    by_cases e : (i, x) = (info, ct)
    · cases e; simp
    · rw [if_neg fun y => e (by
        obtain ⟨rfl, rfl⟩ := List.append_inj y (hx.trans hc.symm); rfl), hh.seen i x hx,
        show ((i, x) == (info, ct)) = false by simpa using e]

theorem step_upkeep (hh : Held K h ck pk c) (O m w) : stepO O cx (.Ready h) 4#u8 m w ⦃ r =>
    r.1 = .Ready h ∧ Returns r.2 (rep (some pk) none false).enc ⦄ := by
  refine step_adv (by decide) (by decide) ?_
  unfold cache.advance
  dsimp only
  unfold cache.ready params.DIGEST_BYTES
  rw [if_neg (by decide), if_neg (by decide), clone_u8, bind_tc_ok]
  step with answer_spec as ⟨a, ha⟩
  exact hh.pub ▸ ha

/-- The action calls with `m`. -/
def Asks (a : act.Act) (m : List Bytes) : Prop := ∃ m', a = .Ask m' ∧ ofMsg m' = m

theorem step_check (O) {m : RMsg} {t x y} (hm : ofMsg m = [t, x, y]) (w) :
    stepO O cx (.Ready h) 7#u8 m w ⦃ r => if y.length = num(digestBytes) then r.1 = .Checking h ∧ Asks r.2 [[3], t, x, y]
      else r.1 = .Ready h ∧ Returns r.2 (rep none none false).enc ⦄ := by
  refine step_adv (by decide) (by decide) ?_
  have l := len_msg hm
  unfold cache.advance
  dsimp only
  unfold cache.ready params.DIGEST_BYTES
  rw [if_neg (by decide), if_pos rfl]
  step as ⟨v, hv⟩
  have ev : v.val.length = y.length := by
    have := congrArg List.length (get_str hm 2 (by simp [l])); simpa [str, ← hv] using this
  split
  · step as ⟨a, ha⟩
    rw [if_pos (by scalar_tac)]
    exact ⟨a, rfl, by rw [ha, hm]; rfl⟩
  · step with answer_spec as ⟨a, ha⟩
    rw [if_neg (by scalar_tac)]
    exact ha

theorem step_eval (hh : Held K h ck pk c) (O) {m : RMsg} {t r} (hm : ofMsg m = [t, r])
    (ht : t.length < 2 ^ 31) (w) :
    stepO O cx (.Ready h) 5#u8 m w ⦃ o =>
      if r.length < 8 * P.ctWords ∨ 2 ^ 20 ≤ r.length then
        o.1 = .Ready h ∧ Returns o.2 (rep none none false).enc
      else match c.lookup (t, r.take (8 * P.ctWords)) with
        | some y => y.length ≤ 2 ^ 24 ∧ ∃ b, accepts T O ck t r = PMF.pure b ∧ o.1 = .Ready h ∧
            Returns o.2 (rep (if b then some y else none) none false).enc
        | none => ∃ k, o.1 = .Waiting h k ∧ str k = r.take (8 * P.ctWords) ++ t ∧ Asks o.2 [[2], t, r] ⦄ := by
  refine step_adv (by decide) (by decide) ?_
  have l := len_msg hm
  unfold cache.advance
  dsimp only
  unfold cache.ready cache.on_eval params.DIGEST_BYTES
  rw [if_pos rfl]
  have hwords := K.words
  step with hwords as ⟨i, hi, hi'⟩
  step as ⟨n, hn⟩
  step as ⟨v, hv⟩
  have ev : str v = r := hv ▸ get_str hm 1 _
  have lv : v.val.length = r.length := by rw [← ev, str, length_bytesV]
  split
  · step with answer_spec as ⟨a, ha⟩
    rw [if_pos (.inl (by scalar_tac))]; exact ha
  split
  · step with answer_spec as ⟨a, ha⟩
    rw [if_pos (.inr (by scalar_tac))]; exact ha
  step as ⟨s, hs, ls⟩
  step with to_vec_gen core.clone.CloneU8 (fun _ => rfl) as ⟨k, hk⟩
  step as ⟨v1, hv1⟩
  have ev1 : str v1 = t := hv1 ▸ get_str hm 0 _
  have lv1 : v1.val.length = t.length := by rw [← ev1, str, length_bytesV]
  have lk : k.val.length + v1.deref.val.length ≤ Usize.max := by rw [hk, dval]; scalar_tac
  step with extend8_spec _ _ lk as ⟨k1, hk1⟩
  have ek : str k1 = r.take (8 * P.ctWords) ++ t := by
    rw [str, hk1, hk, hs, dval, ← ev, ← ev1, ← hi, ← hn, str, ← bytesV_prefix]; simp [bytesV, str]
  step with getB as ⟨o, ho⟩
  have el := hh.seen t (r.take (8 * P.ctWords)) (by rw [List.length_take]; scalar_tac)
  rw [dval, show bytesV k1.val = _ from ek] at ho
  rw [← ho] at el
  have no : ¬ (r.length < 8 * P.ctWords ∨ 2 ^ 20 ≤ r.length) := by scalar_tac
  rcases o with _ | y
  · step as ⟨a, ha⟩
    rw [if_neg no, ← el]
    exact ⟨k1, rfl, ek, a, rfl, by rw [ha, hm]; rfl⟩
  · unfold cache.again
    simp only [bind_assoc]
    have hver := fun a b => K.verify O _ _ a b hh.key
    step with hver as ⟨x, hx⟩
    rw [dval, dval, show bytesV v1.val = t from ev1, show bytesV v.val = r from ev] at hx
    rcases x with _ | x
    · step with answer_spec as ⟨a, ha⟩
      rw [if_neg no, ← el]
      exact ⟨hh.short _ _ ho.symm, _, hx, ha⟩
    · simp only [clone_u8, bind_tc_ok]
      step with answer_spec as ⟨a, ha⟩
      rw [if_neg no, ← el]
      exact ⟨hh.short _ _ ho.symm, _, hx, ha⟩

end Sylvanite.Impl.Cache
