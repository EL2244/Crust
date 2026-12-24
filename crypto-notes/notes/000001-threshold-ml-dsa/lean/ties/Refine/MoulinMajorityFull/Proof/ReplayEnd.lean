import Refine.MoulinMajorityFull.Proof.CoordinatorRoundLand
import Refine.MoulinMajorityFull.Proof.ReplayNext
open Refine.MoulinMajorityFull.Coordinator.Lifted MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch nonceAt cutShow keyShown unbound Fills)
variable {G : Setup} {α β O : Type} {X : Tables} {K : Kem} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {i j : Party G} {parts : List Bytes}
  {l l' : Link G} {p : PreCommit G (PrepResult G)} {log : List Point} {I : Inquiry G} {w : Party G → Option Bytes}

theorem feed_shows (ht : Apart t) {out : Turn → Session G → Option O} {d : Party G → Bytes} {f : List Took × Session G → Host G α}
    {q : ByteBlame.Coordinator G β} {Q} : ∀ (L : List (Party G)) (s : Session G) (I : Inquiry G), L.Nodup → (∀ j ∈ L, j ∈ t.parties ∧ I.answered j = false) →
    s.t = t → s.inquiry = some I → (∀ ys I', I'.log = I.log → (∀ j, I'.answered j = (I.answered j || decide (j ∈ L))) →
      (∀ j, I'.disclosures j = if j ∈ L ∧ (d j).length = disclosureLength t j then d j else I.disclosures j) →
      I'.found = (L.filter fun j => (d j).length ≠ disclosureLength t j).foldl (fun y j => blame t j (d j) y) I.found →
      Trk X log (f (ys, { s with inquiry := some I' })) q Q) →
    Trk X log (feed ofModel (Session.calls K out).disclosure (L.map fun j => (G.point j, d j)) s >>= f) q Q
  | [], s, I, _, _, _, e, u => by simpa [feed, ← e] using u [] I rfl (by simp) (by simp) rfl
  | j :: L, s, I, nd, o, st, e, u => by
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨hj, an⟩ := o j (by simp)
    obtain ⟨I₁, e₁, a1, a2, a3, a4⟩ : ∃ I₁, I.take t j (d j) = some I₁ ∧ I₁.log = I.log ∧ I₁.answered = Function.update I.answered j true ∧
        I₁.disclosures = (if (d j).length = disclosureLength t j then Function.update I.disclosures j (d j) else I.disclosures) ∧
        I₁.found = if (d j).length = disclosureLength t j then I.found else blame t j (d j) I.found := by
      refine ⟨_, if_neg (by simp [an]), ?_⟩
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    rw [List.map_cons, feed_cons]
    simp only [Session.calls, Session.onParty, party_point ht st hj, Option.bind_some, Session.takeDisclosure, e, st, e₁, Option.map_some,
      Option.getD_some]
    refine call_pure (feed_shows ht (out := out) L _ I₁ nd (fun a c => ⟨(o a (by simp [c])).1, ?_⟩) rfl rfl fun ys I' b1 b2 b3 b4 => ?_)
    · rw [a2, Function.update_of_ne (by rintro rfl; exact nj c)]; exact (o a (by simp [c])).2
    · have := u (.waits :: ys) I' (b1.trans a1) (fun a => by rw [b2, a2]; by_cases c : a = j <;> simp [c]) (fun a => by
        rw [b3, a3]
        by_cases c : a = j
        · subst c; by_cases v : (d a).length = disclosureLength t a <;> simp [nj, v]
        · split_ifs <;> simp_all) (by rw [b4, a4, List.filter_cons]; split_ifs <;> simp_all)
      rwa [st] at this

theorem pieces_take : ∀ (a b : ℕ) (d : Bytes), (pieces (.replicate (a + b) 64) d).take a = pieces (.replicate a 64) d
  | 0, _, _ => rfl
  | a + 1, b, d => by rw [Nat.add_right_comm, List.replicate_succ, List.replicate_succ, pieces, pieces, List.take_succ_cons, pieces_take a b]
theorem pieces_getD : ∀ (N q : ℕ) (d : Bytes), q < N → (pieces (.replicate N 64) d).getD q [] = (d.drop (64 * q)).take 64
  | N + 1, 0, d, _ => rfl
  | N + 1, q + 1, d, u => by
    rw [List.replicate_succ, pieces, List.getD_cons_succ, pieces_getD N q _ (by omega), List.drop_drop, show 64 + 64 * q = 64 * (q + 1) by omega]
theorem pieces_len : ∀ (N : ℕ) (d : Bytes), 64 * N ≤ d.length → (pieces (.replicate N 64) d).length = N ∧ ∀ x ∈ pieces (.replicate N 64) d, x.length = 64
  | 0, _, _ => ⟨rfl, nofun⟩
  | N + 1, d, e => by
    obtain ⟨a, b⟩ := pieces_len N (d.drop 64) (by rw [List.length_drop]; omega)
    exact ⟨congrArg (· + 1) a, List.forall_mem_cons.2 ⟨List.length_take_of_le (by omega), b⟩⟩
theorem flatten_inj {n : ℕ} : ∀ {A B : List Bytes}, (∀ x ∈ A, x.length = n) → (∀ x ∈ B, x.length = n) → A.length = B.length →
    A.flatten = B.flatten → A = B
  | [], [], _, _, _, _ => rfl
  | a :: A, b :: B, u, v, e, f => by
    rw [List.flatten_cons, List.flatten_cons] at f
    have := List.append_inj f ((u a (by simp)).trans (v b (by simp)).symm)
    rw [this.1, flatten_inj (fun x m => u x (by simp [m])) (fun x m => v x (by simp [m])) (by simpa using e) this.2]
theorem shown_eq (e : I.disclosures j = (w j).getD []) : (cutShow t w j).take (Road.many t j) = I.seeds t j ∧
    ∀ a ∈ t.partners j, keyShown t w j a = I.runs t j a ∧ I.runs t j a = keyOf t j (I.disclosures j) a := by
  refine ⟨(pieces_take ..).trans (by rw [Inquiry.seeds, e]; rfl), fun a ha => ⟨?_, if_pos ha⟩⟩
  rw [keyShown, cutShow, pieces_getD _ _ _ (Nat.add_lt_add_left (List.idxOf_lt_length_of_mem ha) _), Inquiry.runs, if_pos ha, e]; rfl
theorem octets_form (hb : Batch t) (c : Chronicle X { bareLink t 0 i with parts := parts } h l p) (two : 2 ≤ h.length) (hj : j ∈ t.parties) :
    ((h.octets 0 j).length = many t j ∧ ∀ x ∈ h.octets 0 j, x.length = 192) ∧
      (h.octets 1 j).length = (t.partners j).length ∧ ∀ x ∈ h.octets 1 j, x.length = 192 := by
  have at' (n) (hn : n < 2) (s) (hs : Field.octets s ∈ t.rounds.getD n []) :
      ∃ l : Link G, l.task = t ∧ l.n = n ∧ List.Forall₂ Fills (sentForm l j (.octets s)) (h.octets n j) := by
    obtain ⟨e, u⟩ : ∃ g, h[n]? = some g := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨F, A, -⟩ := c.each hb u
    have len : e.1.n = n := by rw [A.n, List.length_take]; omega
    have fm := F.fitted.formed (A.t ▸ hj : j ∈ e.1.task.parties)
    have fs : (e.2.1 j).map (·.1) = t.rounds.getD n [] := by rw [fm.1, fields_of A.attempts, A.t, len]
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 (fs ▸ hs)
    refine ⟨e.1, A.t, len, ?_⟩
    rw [RoundLog.octets, u, Option.elim_some, octets_eq hb (by have := (commit_le t).2; omega) fs hx (by rw [ex]), ← ex]
    exact fm.2 x hx
  have all {N} {x : List Bytes} (fi : List.Forall₂ Fills (.replicate N ([], 192)) x) : x.length = N ∧ ∀ y ∈ x, y.length = 192 :=
    ⟨by rw [← fi.length_eq, List.length_replicate], Road.right_of_forall₂ (R := fun a b => a = (([] : Form), 192) ∧ Fills a b)
      (List.forall₂_and_left _ _ |>.2 ⟨fun _ m => List.eq_of_mem_replicate m, fi⟩) fun _ _ v => (v.1 ▸ v.2).bytes⟩
  obtain ⟨l₀, t₀, n₀, f₀⟩ := at' 0 (by omega) (t.rounders.sort (· ≤ ·)) (by
    obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb <;> simp [Task.rounds])
  obtain ⟨l₁, t₁, n₁, f₁⟩ := at' 1 (by omega) t.partyList (by
    obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb <;> simp [Task.rounds])
  simp only [sentForm, Field.senders, t₀, n₀, t₁, n₁, mem_sort, if_true, Linking.Keep.mem_olds, hj, not_true, if_false, one_ne_zero,
    List.map_const'] at f₀ f₁
  refine ⟨?_, all f₁⟩
  unfold many
  split_ifs at f₀ ⊢
  · exact all f₀
  · generalize h.octets 0 j = x at f₀; cases f₀; simp
def Bound (X : Tables) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (I : Inquiry G) (j : Party G) : Prop :=
  (∀ y ∈ (I.seeds t j).zipIdx, (X.gOf "seed" (seedIn t h j y.1 y.2)).read 0 192 = (h.octets 0 j).getD y.2 []) ∧
    (t.partners j).map (keyHashV X t (sidAt X h) j (I.runs t j)) = h.octets 1 j
theorem evals_unbound (e : I.disclosures j = (w j).getD []) (ht : l'.task = t) (rid : l'.sid = sidAt X h) :
    Evals X (unbound l' h w j) (decide (¬ Bound X t h I j)) := by
  subst ht
  obtain ⟨a, b⟩ := shown_eq (t := l'.task) e
  unfold unbound RoundLog.fails
  rw [a]
  refine (evals_mapM (v := keyHashV X l'.task (sidAt X h) j (I.runs l'.task j)) _ fun x hx => ?_).bind ((evals_anyM (v := fun y =>
    decide ((X.gOf "seed" (seedIn l'.task h j y.2 y.1)).read 0 192 ≠ (h.octets 0 j).getD y.1 [])) _ fun y _ =>
      (evals_gAt _ _).bind (evals_pure _)).bind ?_)
  · rw [(b x hx).1, rid]; exact (evals_gAt _ _).map _
  · convert evals_pure _ using 1
    simp only [Bound, not_and_or, List.any_map, List.any_eq_true, Function.comp, Prod.fst_swap, Prod.snd_swap, decide_eq_true_eq, not_forall,
      exists_prop, ne_eq]
theorem lead_meets (hb : Batch t) (c : Chronicle X { bareLink t 0 i with parts := parts } h l p) (two : 2 ≤ h.length) (hj : j ∈ t.parties)
    (R : Logged X log { bareLink t 0 i with parts := parts } h I.log) (len : (I.disclosures j).length = disclosureLength t j) (l₁) :
    Lead X l₁ ((!·) <$> compute (I.log.meets t j (I.disclosures j))) fun l₂ b => b = decide (¬ Bound X t h I j) ∧
      ∀ y ∈ (I.seeds t j).zipIdx, .inr (.g (label "seed") (encode (seedIn t h j y.1 y.2))) ∈ l₂ := by
  obtain ⟨no, rid⟩ := log_nonce (X := X) hb c (by omega) (logged_head R two)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := octets_form hb c two hj
  have idx := List.idxOf_lt_length_of_mem (Linking.Keep.mem_olds.2 hj)
  have told (n) (hn : n < 2) : (I.log.told.getD n []).getD (t.partyList.idxOf j) [] = (h.octets n j).flatten := by
    rw [R.told]; interval_cases n <;> simp [bareLink, List.getElem?_eq_getElem idx]
  have c0 := computes_hash (X := X) "rid" (I.log.parts ++ sixties (I.log.commons.headD []))
  rw [show X.hashed _ _ = sidAt X h from R.parts ▸ rid] at c0
  have c1 (y : Bytes × ℕ) : Computes X ((·.read 0 192) <$> gAt "seed" [y.1, I.log.nonce t j, le 2 (t.number j), le 2 y.2])
      ((X.gOf "seed" (seedIn t h j y.1 y.2)).read 0 192) := by rw [no j hj]; exact (computes_g _ _).map _
  have c2 := computes_mapM (X := X) (v := keyHashV X t (sidAt X h) j (I.runs t j)) (f := fun a => (·.read 0 192) <$>
    gAt "key" (keyOf t j (I.disclosures j) a :: sidAt X h :: ((bareLink t 0 j).ends a).map (le 2 ∘ t.number))) (t.partners j) fun a ha => by
      rw [keyHashV, Inquiry.runs, if_pos ha]; exact (computes_g _ _).map _
  have c1' := computes_mapM (X := X) (seedsOf t j (I.disclosures j)).zipIdx fun y _ => c1 y
  refine Lead.map (lead_compute (c0.bind (c1'.bind (c2.bind (computes_pure _)))) ⟨?_, fun y hy => List.mem_append_left _ ?_⟩)
  · have many' : (seedsOf t j (I.disclosures j)).length = many t j := (pieces_len (many t j) (I.disclosures j) (by rw [len, disclosureLength]; omega)).1
    beta_reduce
    rw [told 0 (by omega), told 1 (by omega), ← decide_not, decide_eq_decide]
    refine not_congr (and_congr ⟨fun e y hy => ?_, fun e => congrArg _ (List.ext_getElem (by simp [a1, many']) fun q b1 b2 => ?_)⟩
      ⟨flatten_inj (by simp [keyHashV, Road.read_size]) a4 (by simp [a3]), congrArg _⟩)
    · rw [← flatten_inj (List.forall_mem_map.2 fun _ _ => Road.read_size ..) a2 (by simp [a1, many']) e]
      have := List.mem_zipIdx_iff_getElem?.1 hy
      simp [List.getD_eq_getElem?_getD, List.getElem?_zipIdx, show (seedsOf t j (I.disclosures j))[y.2]? = some y.1 from this]
    · rw [List.getElem_map, e _ (by exact List.getElem_mem (l := (seedsOf t j (I.disclosures j)).zipIdx) _), List.getElem_zipIdx, Nat.zero_add, List.getD_eq_getElem _ _ b2]
  · refine c0.right (c1'.left (asks_mapM _ (fun y _ => c1 y) y hy ?_))
    rw [no j hj]; exact (computes_g _ _).asks_map (asks_fn _)
theorem partners_line (hb : Batch t) (i : Party G) : t.partners i = t.partyList.filter (· ∈ t.partners i) := by
  have nd : t.partyList.Nodup := sort_nodup ..
  have sub : (t.partners i).Sublist t.partyList := by
    unfold Task.partners
    rw [hb.news, List.append_nil]
    refine List.erase_sublist.trans ?_
    split_ifs
    · exact .refl _
    · obtain ⟨S, key, K, rfl⟩ := hb.form; exact List.take_sublist ..
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((pairwise_sort ..).sublist sub) ((pairwise_sort ..).filter _) ?_
  exact (List.perm_ext_iff_of_nodup (nd.sublist sub) (nd.filter _)).2 fun a => by simpa using fun m => sub.subset m
theorem pairs_is (hG : G.Ok) (hb : Batch t) (e : ∀ j ∈ t.parties, I.disclosures j = (w j).getD []) :
    List.Forall₂ (fun (e : ℕ × ℕ) (e' : Finset (Party G)) => e.1 < e.2 ∧ e'.image G.point = {e.1, e.2}) (I.pairs t) (Road.unequal t w) := by
  have mo {j : Party G} : j ∈ t.partyList ↔ j ∈ t.parties := Linking.Keep.mem_olds
  rw [Inquiry.pairs, Road.unequal, List.product, List.filterMap_flatMap, List.flatMap_def, List.flatMap_def]
  refine List.rel_flatten (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a ha => ?_)))
  rw [partners_line hb a, List.filter_filter, List.filterMap_map, ← List.filterMap_eq_map, List.filterMap_filter]
  refine rel_filterMap _ fun b hb' => ?_
  by_cases c : b ∈ t.partners a
  · have k1 := (shown_eq (t := t) (e a (mo.1 ha))).2 b c
    have k2 := (shown_eq (t := t) (e b (mo.1 hb'))).2 a (Road.partners_symm hb (mo.1 ha) c)
    simp only [Function.comp, k1.1, k2.1, k1.2, k2.2, c, true_and, decide_true, Bool.and_true, decide_eq_true_eq]
    split_ifs with v
    · exact .some ⟨(hG.2 t.committee).1 (hb.1.1 (mo.1 ha)) (hb.1.1 (mo.1 hb')) v.1, by simp⟩
    · exact .none
  · simp [c]
theorem evals_own (e : I.disclosures j = (w j).getD []) (ht : l'.task = t) (rid : l'.sid = sidAt X h) (nu : l'.ditherSalt = nuAt h) (ne : nuAt h ≠ []) :
    Evals X (h.own l' j ((cutShow t w j).take (Road.many t j)) (keyShown t w j)) (I.own X t h j) := by
  subst ht
  obtain ⟨a, b⟩ := shown_eq (t := l'.task) e
  have arc (key x y) : Evals X (Road.arcCode l' key x y) (arcV X l'.task key x y) := by
    have one (u q) : Evals X ((l'.streamId x y u q).input.elim (pure 0) fun z => ByteBlame.gAt (G := G) z.1 (key :: z.2)) (oneV X l'.task key x y u q) := by
      unfold oneV
      rw [show (bareLink l'.task 0 x).streamId x y u q = l'.streamId x y u q from rfl]
      rcases (l'.streamId x y u q).input with _ | z
      exacts [evals_pure _, evals_gAt _ _]
    rw [← funext (uses_getD (arcV X l'.task key x y))]
    exact (evals_mapM _ fun u _ => ((one u false).map _).seq (one u true)).map _
  rw [Road.own_eq, a]
  refine (evals_mapM _ fun x hx => ?_).bind ((evals_mapM (v := ditherV X l'.task (sidAt X h) (nuAt h) j) _ fun y _ => ?_).bind (evals_pure _))
  · rw [(b x hx).1]; exact ((arc _ _ _).map _).seq (arc _ _ _)
  · rw [dithers, if_neg (nu ▸ ne), ← rid, ← nu]
    exact (evals_each 8 _ _ fun _ => evals_gAt _ _).map _
end Refine.MoulinMajorityFull.Coordinator.Again
