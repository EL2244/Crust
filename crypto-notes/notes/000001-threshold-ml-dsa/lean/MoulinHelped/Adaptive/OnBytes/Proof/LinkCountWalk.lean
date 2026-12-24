-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCountWalk`.
import MoulinHelped.Proof.ByteAudit
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCountField
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Count
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kit G} {l : Link G}

theorem j_twice {α β γ : Type} {p : W G γ} {q r : W G α} {f : α → W G β} {x : Prop} [Decidable x] {A B C Q} (hp : J p 0 1 0) (hq : J q 0 1 0)
    (hr : J r 0 2 0) (u : ∀ y, J (f y) A (B - 2) C Q) (lb : 2 ≤ B := by omega) : J (if x then p >>= fun _ => q >>= f else r >>= f) A B C Q := by
  split_ifs
  exacts [j_then hp fun _ _ => j_then hq fun y _ => (u y).mono, j_then hr fun y _ => (u y).mono]
def isOctets : Field G → Bool | .octets _ => true | _ => false
theorem j_counted {ι α : Type} {f : ι → W G α} (p : ι → Bool) {b : ℕ} (L : List ι) (h : ∀ i ∈ L, J (f i) 0 b (p i).toNat) :
    J (L.mapM f) 0 (L.length * b) (L.countP p) := by
  induction L with
  | nil => exact j_pure
  | cons i L ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, List.countP_cons]
    exact j_then (h i (by simp)) (fun _ _ => j_then (ih fun j m => h j (by simp [m])) (fun _ _ => j_pure) (lc := by cases p i <;> simp))
      (lc := by cases p i <;> simp)
theorem octets_le (l : Link G) : l.fields.countP isOctets ≤ 1 := by
  have get {L : List (List (Field G))} (u : L.all (fun F => (F.countP isOctets).ble 1) = true) (n) : (L.getD n []).countP isOctets ≤ 1 := by
    rw [List.getD]; rcases e : L[n]? with _ | F
    exacts [by simp, Nat.le_of_ble_eq_true (List.all_eq_true.1 u F (List.mem_of_getElem? e))]
  unfold Link.fields; split_ifs
  exacts [get (by rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl) _, get rfl _, get rfl _]
theorem j_put' (h : Small l) (c : ℕ) (y : Response G) : J (l.put c y) 0 3064 1 := by
  have one (b : Message G) : J (l.message b) 0 3064 1 := by
    refine j_map (J.mono (j_counted isOctets (b := 766) _ fun f m => ?_)
      (lb := by have := (List.length_filter_le (fun f : Field G => decide (l.party ∈ f.senders l.task)) _).trans (fit_fields h).1; omega)
      (lc := ((List.filter_sublist.countP_le).trans (octets_le l))))
    have m := List.mem_of_mem_filter m
    have e : J (l.entry b f) 0 510 (isOctets f).toNat := by cases f <;> first | exact j_entry h b _ | exact j_pure
    refine j_then e fun x _ => ?_
    cases f <;> first | exact j_pure | exact j_map (j_loop 256 1 0 (targets_le h m _) fun _ _ => j_plain)
  cases y <;> first | exact j_modify (fun s i => inv_set (by exact h) c s i) (one _) | exact j_modify (fun s i => inv_set (by exact h) c s i) j_pure
theorem j_owing (h : Small l) (r : Broadcast G) : J (l.owing r) 0 1 1 fun l' => Small l' ∧ l'.task = l.task := by
  unfold Link.owing; split_ifs
  · exact j_then (j_hash _ _) fun y _ => j_map (J.mono (j_named (l := { l with ctx := y }) (by exact h)) fun _ _ => ⟨h, rfl⟩)
  · exact j_pure ⟨h, rfl⟩
  · exact j_map (J.mono j_plain fun _ _ => ⟨h, rfl⟩)
  · exact j_pure ⟨h, rfl⟩
theorem j_reply (h : Small l) (c : ℕ) (common private' : Bytes) : J (l.reply k c common private') 1 6000 6 := by
  unfold Link.reply
  refine j_get fun s _ => j_need fun _ => j_modify (fun s i => inv_set (by exact h) c s i) ?_
  rcases e : l.cut common private' with _ | x
  · exact j_fail
  have n := cut_le h e
  dsimp only
  suffices rest : J _ 1 5490 5 by
    rcases x.listed l.party with _ | y
    · exact J.mono rest
    · exact j_then (j_entry h _ _) fun _ _ => j_need fun _ => rest
  refine j_then (j_spoiled n) fun bad _ => j_ite (a := 0) (b := 1) (c := 0) (P := fun _ => True)
    (by split_ifs; exacts [j_hash _ _, j_pure]) fun rid _ => j_then (a := 0) (b := 1) (c := 0) (P := fun _ => True)
    (by unfold Link.facts; split_ifs; exacts [by rw [map_eq_pure_bind]; exact j_then j_plain fun _ _ => j_pure, j_pure, j_pure])
    fun m _ => j_then (j_hash _ _) fun dg _ => ?_
  refine j_ite (a := 0) (b := 1281) (c := 0) (P := fun l' => Small l' ∧ l'.task = l.task)
    (by split_ifs; exacts [j_keyed (by exact h) n s, j_pure ⟨h, rfl⟩]) fun l' h' => ?_
  refine j_ite (a := 1) (b := 0) (c := 0) (P := fun _ => True) (by split_ifs; exacts [j_ora, j_pure]) fun a _ => ?_
  refine j_twice j_plain (j_map j_plain) j_pure fun wide => ?_
  have u : Small { l' with ditherSalt := if l'.n = 2 then x.word else l'.ditherSalt
                           audited := if l'.n = 3 then (l'.common x s a common).audited else l'.audited
                           masked := if l'.n = 19 ∧ l'.attempts = 0 ∧ l'.task.attempts ≠ 0 then decoded l'.task (l'.common x s a common).list else l'.masked
                           rid := if l'.n = 1 then (⟨l.task, [l'.common x s a common]⟩ : Transcript G).sid else l'.rid, wide := wide
                           past := marked m (l'.common x s a common) :: l'.past, fallen := s.fallen } := by
    refine ⟨h'.1.1, h'.1.2.1, h'.1.2.2.1, ?_⟩
    dsimp only; split_ifs
    exacts [(Byte.audit_count' a (Nat.le_add_left ..) 0).2.trans_le (audits_le h'.1.2.1).1, h'.1.2.2.2]
  refine j_then (j_owing u _) fun l₂ ⟨u, t₂⟩ => ?_
  refine j_then j_plain fun before _ => j_then (j_named u) fun said _ => j_then j_plain fun now _ => j_modify (fun _ i => i) ?_
  have u' := u.turn (t₂.trans h'.2) (before.1.length < now.1.length ∧ l.task.slots ≠ 0)
  by_cases e : before.2.length < now.2.length
  · rw [if_pos e]; exact j_modify (fun _ i => i) (J.mono (j_put' (by exact u') c _))
  · rw [if_neg e]; exact J.mono (j_put' (by exact u') c _)
theorem j_start (j : Party G) (t : Task G) (keys : Party G → ℕ) (parts : List Bytes) (version : Bytes) (s : Wires G)
    (a : (t.partyList ++ t.receiverList).length ≤ 256) (b : t.attempts ≤ 255) : J (do
      need' (version = text "moulin-h-1")
      let c ← down .count
      let .sent b ← down (.start j t) | failure
      let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
      down (.sec (.source (k.host j)))
      let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
        let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568
        need' (k.K.key key)
        let some y ← down (.sec (.enc (if i ∈ s.fallen then .inr key else .inl (k.host i)))) | failure
        pure (i, y)
      if t.attempts = 0 then down (.sec (.source (k.host j)))
      let nonce ← down (.sec .nonce)
      let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => down (.sec .seed)
      let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
      modify fun s => { s with links := s.links ++ [l] }
      l.put s.links.length (.sent b) : W G Bytes) 0 5000 4 := by
  refine j_need fun _ => j_then j_plain fun c _ => j_then j_plain fun y _ => ?_
  cases y <;> try exact j_fail
  have h : Small ({ party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys } : Link G) := ⟨a, b, by simp, by simp⟩
  refine j_then j_plain fun _ _ => j_then (j_mapM (b := 1) (c := 0) _ 1024 ((flat_le (n := 256) fun f m =>
    targets_le h (List.mem_of_mem_filter m) j).trans ?_) fun i _ => j_need fun _ => j_then j_plain fun y _ => ?_) fun sent _ => ?_
  · have := (List.length_filter_le (fun f : Field G => decide (j ∈ f.senders t)) _).trans (fit_fields h).1; omega
  · cases y; exacts [j_fail, j_pure]
  have v : (if j ∈ t.rounders then t.candidates else 0) ≤ 510 := by have := (audits_le b).2; split_ifs <;> omega
  generalize (if j ∈ t.rounders then t.candidates else 0) = n at v ⊢
  suffices rest : J _ 0 3900 4 by
    split_ifs
    exacts [j_then j_plain fun _ _ => J.mono rest, J.mono rest]
  refine j_then j_plain fun nonce _ => j_then (j_mapM (b := 1) (c := 0) _ 510 (by rwa [List.length_range])
    fun _ _ => j_plain) fun seeds e => ?_
  have u : seeds.length ≤ 510 := by rwa [e, List.length_range]
  exact j_modify (fun s i => inv_add (by exact ⟨a, b, u, by simp⟩) s i) (J.mono (j_put (by exact ⟨a, b, u, by simp⟩) _ _))
theorem j_opening (ok : G.Fit) (j : Party G) (data : Bytes) : J (startRun k j data) 1 6000 6 := by
  unfold startRun
  refine j_get fun s _ => ?_
  split
  swap; · exact j_fail
  dsimp only
  split
  swap; · exact j_fail
  split
  · exact j_need fun _ => J.mono (j_start j _ _ _ _ s (seats_le ok subset_rfl) (Nat.zero_le _))
  · exact j_then (j_keyHash _) fun _ _ => j_need fun _ =>
      J.mono (j_start j _ _ _ _ s (seats_le ok (filter_subset ..)) (Nat.le_of_lt_succ (Fin.is_lt _)))
  · exact j_then (j_keyHash _) fun _ _ => j_need fun _ =>
      J.mono (j_start j _ _ _ _ s (seats_le ok (filter_subset ..)) (Nat.le_of_lt_succ (Fin.is_lt _)))
  · split
    swap; · exact j_fail
    exact j_then (j_keyHash _) fun _ _ => j_need fun _ => J.mono (j_start j _ _ _ _ s (seats_le ok (filter_subset ..)) (Nat.zero_le _))
  · exact j_fail
theorem streams_le (o : Party G) : (l.streamIds o).length ≤ 160 := by
  simp only [Link.streamIds, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons, List.length_nil]
  split_ifs <;> simp only [List.length_map, List.length_nil, List.length_cons, List.length_finRange] <;> omega
theorem j_act (ok : G.Fit) (x : ByteMove G) : J (act k x) 1 6000 6 := by
  cases x with
  | committee ρ data => exact j_get fun s i => j_then (j_hash _ _) fun _ _ => j_need fun _ => j_set (by exact i) j_pure
  | outside h ct y i j low high =>
    refine j_get fun s i => j_then (a := 0) (b := 1) (c := 0) (P := fun _ => True) (by cases y <;> exact j_hash _ _) fun _ _ =>
      j_need fun _ => j_set (by exact i) (J.mono j_plain)
  | hedge y n => exact j_then j_plain fun _ _ => j_pure
  | refused c o =>
    refine j_get fun s i => ?_
    rcases s.links[c]? with _ | l
    · exact j_fail
    have all := j_mapM (f := fun x => down (G := G) (.sec (.refused x.1 x.2))) (b := 1) (c := 0) _ 160 (streams_le (l := l) o) fun _ _ => j_plain
    exact j_need fun _ => j_map (all.mono fun _ _ => trivial)
  | start j data => exact j_opening ok j data
  | reply c common private' =>
    refine j_get fun s i => ?_
    rcases e : s.links[c]? with _ | l
    exacts [j_fail, j_reply (i l (List.mem_of_getElem? e)) c common private']
  | abort c =>
    refine j_get fun s i => ?_
    rcases e : s.links[c]? with _ | l
    · exact j_fail
    have h := i l (List.mem_of_getElem? e)
    refine j_need fun _ => j_modify (fun s i => inv_set (by exact h) c s i) (j_then (j_named h) fun y _ => ?_)
    cases y; exacts [j_fail, j_pure]
  | sign c data =>
    refine j_get fun s i => ?_
    rcases e : s.links[c]? with _ | l
    · exact j_fail
    have h := i l (List.mem_of_getElem? e)
    dsimp only
    split
    swap; · exact j_fail
    refine j_need fun _ => j_then j_plain fun _ _ => j_then (j_hash _ _) fun _ _ => j_ite (a := 0) (b := 1) (c := 1) (P := fun _ => True)
      (by split_ifs; exacts [J.mono (j_named (n := rfl) (by exact h)), J.mono j_plain]) fun y _ => ?_
    cases y <;> try exact j_fail
    exact j_set (inv_add (by exact h) s i) (J.mono (j_put (by exact h) _ _))
  | _ => exact j_fail
theorem fall_spends (w : Vault G → ℕ) (h : Party G) (s : Wires G) (i : Inv s) {n : ℕ}
    (l : ∀ F L R, w (.fall h ((k.places h).sort (· ≤ ·)) F L R) ≤ n) : MoulinHelped.Byte.WSpends w (fallHost k h s) n fun r _ => Inv r.2 := by
  by_cases c : k.host h = h ∧ h ∉ s.fallen ∧ G.Bears (s.fallen ∪ k.places h)
  · have e : fallHost k h s = down (.fall h ((k.places h).sort (· ≤ ·)) s.fallen (s.links.filter (·.attempts = 0)) s.rounds) { s with
        fallen := s.fallen ∪ k.places h, links := s.links.map fun l : Link G => if l.party ∈ k.places h then { l with isOpen := false } else l } := by
      unfold fallHost
      show (need' _ >>= _) s = _
      unfold need'; rw [if_pos c]; rfl
    rw [e]
    refine ⟨l _ _ _, fun _ x m => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    split_ifs <;> exact i y hy
  · have e : fallHost k h s = .ret (none, s) := by
      unfold fallHost
      show (need' _ >>= _) s = _
      unfold need'; rw [if_neg c]; rfl
    rw [e]; exact i
theorem answer_spends (ok : G.Fit) (x : ByteMove G) (o : ¬ ByteMove.isOra x) (s : Wires G) (i : Inv s) (w : Vault G → ℕ) (a b c n : ℕ)
    (h1 : ∀ v, Vault.isOra v → w v ≤ a) (h2 : ∀ v, ¬ Vault.isOra v → named v = none → Steady v → w v ≤ b)
    (h3 : ∀ v l, named v = some l → Small l → w v ≤ c) (h4 : ∀ h F L R, w (.fall h ((k.places h).sort (· ≤ ·)) F L R) ≤ n)
    (l : 1 * a + 6000 * b + 6 * c ≤ n) : MoulinHelped.Byte.WSpends w (Wires.answer k x s) n fun r _ => Inv r.2 := by
  have e (x : ByteMove G) : MoulinHelped.Byte.WSpends w (act k x s) n fun r _ => Inv r.2 :=
    ((j_act ok x s i).mono (fun _ r => r.1) le_rfl le_rfl le_rfl).weigh w a b c h1 h2 h3 l
  cases x with
  | ora z => exact (o rfl).elim
  | fn f => exact (o rfl).elim
  | fall h => exact fall_spends w h s i (h4 h)
  | _ => simp only [Wires.answer]; exact e _
end MoulinHelped.Adaptive.OnBytes.Linking.Count
