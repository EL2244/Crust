import MoulinMajority.Proof.LinkFindEmptyWalk
import MoulinMajority.Proof.LinkFindLate
import MoulinMajority.WithoutKeyFile.Proof.GateHand
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding MoulinMajority.ByteBlame.Road.Empty
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} {k : Kit G} {g : Fix'} {z z' : Road.St G} {m : ByteBlame.CoordRuns G} {l : Link G} {t : Task G} {h : ByteBlame.RoundLog G} {i j : Party G}

export MoulinMajority.ByteBlame.Road.Empty (On On.refl On.trans Tied Under Fits step_on Out Least All Done Led Pinned Cleaned noted)
theorem gives_and {p : ByteBlame.Coordinator G α} {Q Q' : α → ByteBlame.CoordRuns G → Road.St G → Prop} (a : Gives k g p m z Q) (b : Gives k g p m z Q') :
    Gives k g p m z fun x m z => Q x m z ∧ Q' x m z := Wp.and a b
theorem gives_on {p : ByteBlame.Coordinator G α} {Q : α → ByteBlame.CoordRuns G → Road.St G → Prop} (a : Gives k g p m z Q) (t : Tied z.2) :
    Gives k g p m z fun x m z' => Q x m z' ∧ On z.2 z'.2 ∧ Tied z'.2 := a.both (steady_on z) ⟨.refl _, t⟩ fun _ _ _ u v => ⟨v, u⟩
theorem fails_is (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (seeds : List (ℕ × Bytes)) : Yields k g (h.fails l i seeds) z
    (seeds.any fun p => decide ((seen g (sh z.2) "seed" (p.2 :: seedAt l h i p.1)).read 0 192 ≠ (h.octets 0 i).getD p.1 [])) := by
  unfold RoundLog.fails
  exact yields_anyM _ fun ⟨c, x⟩ => (yields_g F ok law hz _).bind (yields_pure _)
theorem ending_clean (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (b : Batch l.task) {y : Road.Flown G} {c L} (two : 2 ≤ h.length)
    (nu : l.ditherSalt ≠ []) (free : h.length ≠ lockAt l.task)
    (all : ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).party = j ∧ (L j).isOpen ∧ (L j).task = l.task ∧ (L j).sid = l.sid ∧
      (L j).ditherSalt = l.ditherSalt ∧ (L j).n = h.length ∧ Road.Waits g l.task h j (L j) z) :
    Gives k g (ByteBlame.RoundLog.discloseAndReplay l (h ++ [y]) c) m z fun x _ z' => Good k g z' ∧ Grown g z z' ∧
      (x.Nonempty ∨ ∃ o, Cleaned g l (h ++ [y]) L z (sh z'.2) o) := by
  rw [Road.ending_eq]
  refine Gives.bind ((gather_rule F ok law hz false (fun j => [c j]) (fun _ => True)
    (fun j z => z.1.links[c j]? = some (L j) ∧ Road.Waits g l.task h j (L j) z) (fun j w _ z => ∃ x x', List.Forall₂ (Shows (sh z.2)) (L j).seeds x ∧
      List.Forall₂ (fun i => Shows (sh z.2) ((L j).runs i)) (l.task.partners j) x' ∧ w = some (x ++ x').flatten)
    (apart_links (fun j hj => ⟨(all j hj).1, (all j hj).2.1, (all j hj).2.2.1⟩) fun _ _ u => (List.mem_singleton.1 u).symm)
    (fun j _ _ _ _ gr sp u => have := sp _ (List.mem_singleton_self _); ⟨(this _ u.1).1, u.2.keep u.1 gr this⟩)
    (fun _ _ _ _ _ _ _ gr _ ⟨x, x', a1, a2, a3⟩ => ⟨x, x', a1.imp fun _ _ => gr.later.shows _ _, a2.imp fun _ _ => gr.later.shows _ _, a3⟩)
    (fun j hj z₁ w z₂ g₁ _ _ _ _ ⟨at', u⟩ mk => ⟨trivial, ?_, nofun⟩)
    (fun j hj _ u => .inr (mutes u.1 (all j hj).2.2.1 ((all j hj).2.2.2.2.1 ▸ b)).2) trivial fun j hj => ⟨(all j hj).2.1, (all j hj).2.2.2.2.2.2.2.2⟩).mono
    fun w m₁ z₁ ⟨le, g₁, gr, _, said, hd, post⟩ => ?_)
  · obtain ⟨-, -, a1, a2, a3, -, -, a4, -⟩ := all j hj
    obtain ⟨u1, -, a, ha, -, -, -, -, ⟨x, f, -, v2, v3, -⟩, -⟩ := u
    have := F.shown G k g ok law _ _ _ _ _ _ g₁ at' a2 (a3 ▸ b) u1 (by omega) (fun a' e y e' => ?_) mk
    · rwa [a3, a1] at this
    cases ha.symm.trans e; cases v2.symm.trans e'
    exact fun u => free ((List.length_map ..).symm.trans (((F.staged G _ ok.1 b).fly j _ _ f (gots_eq ▸ v3)).2.2.1.1 u))
  have len (j) (hj : j ∈ l.task.parties \ G.corrupt) : (L j).seeds.length = many l.task j := by
    obtain ⟨-, a0, a1, -, a3, -, -, -, u1, -⟩ := all j hj
    have := (made_early hz (List.mem_of_getElem? a0) u1).2.seeds.2.2
    simpa only [stat, a1, a3, many] using this
  dsimp only
  split_ifs with some'
  · exact Gives.pure ⟨g₁, gr, .inl some'⟩
  have long (i) (hi : i ∈ l.task.parties) := pieces_long (many l.task i + (l.task.partners i).length) ((w.1 i).getD []) (by
    obtain ⟨d, e, -, u⟩ := Road.taken_none some' hi; rw [e]; exact u)
  have shown (j) (hj : j ∈ l.task.parties \ G.corrupt) : List.Forall₂ (Shows (sh z₁.2)) (L j).seeds ((cutShow l.task w.1 j).take (many l.task j)) ∧
      ∀ i ∈ l.task.partners j, Shows (sh z₁.2) ((L j).runs i) (keyShown l.task w.1 j i) := by
    obtain ⟨x, x', a1, a2, a3⟩ := (post j hj).1.resolve_left fun u => (taken_honest hd some' hj).2.1 u.1
    have n : x.length = many l.task j := a1.length_eq.symm.trans (len j hj)
    have e : cutShow l.task w.1 j = x ++ x' := by
      rw [cutShow, (taken_honest hd some' hj).1, a3, ← n, a2.length_eq, ← List.length_append]
      exact pieces_flatten fun e he => (List.mem_append.1 he).elim (right_of_forall₂ a1 (fun _ _ v => v.1) e) (right_of_forall₂ a2 (fun _ _ v => v.1) e)
    refine ⟨by rwa [e, List.take_left' n], fun i hi => ?_⟩
    have := getD_of_forall₂ a2 (List.idxOf_lt_length_of_mem hi) i []
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hi), List.getElem_idxOf] at this
    rwa [keyShown, e, ← n, List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  let s := sh z₁.2; let H := h ++ [y]
  let sd (i : Party G) := (cutShow l.task w.1 i).take (many l.task i)
  let v (i : Party G) : Bool := decide ((((sd i).zipIdx.map Prod.swap).any fun p => decide ((seen g s "seed" (p.2 :: seedAt l H i p.1)).read 0 192 ≠
    (H.octets 0 i).getD p.1 [])) = true ∨ ((l.task.partners i).map fun j => (seen g s "key" (keyShown l.task w.1 i j :: Finding.keyAt l i j)).read 0 192) ≠ H.octets 1 i)
  have yv (i) : Yields k g (unbound l H w.1 i) z₁ (v i) := by
    unfold unbound
    refine (yields_mapM (v := fun j => (seen g s "key" (keyShown l.task w.1 i j :: Finding.keyAt l i j)).read 0 192) _ fun j =>
      (yields_g F ok law g₁ _).map _).bind ((fails_is (h := H) (l := l) (i := i) F ok law g₁ ((sd i).zipIdx.map Prod.swap)).bind ?_)
    exact yields_pure _
  refine (yields_filterM _ yv).then ?_
  split_ifs with fd
  · exact Gives.pure ⟨g₁, gr, .inl (fd.imp_right .inl)⟩
  rw [not_or, not_not, not_not, List.filter_eq_nil_iff] at fd
  let o (i : Party G) : PartyState G := ⟨fun j => (((l.task.partners i).map fun j => (j, Road.arcAt g s l (keyShown l.task w.1 i j) i j,
    Road.arcAt g s l (keyShown l.task w.1 i j) j i)).lookup j).getD 0, handedAt l.task H i, (((sd i).zipIdx.map (dithAt g s l i)).getD · 0)⟩
  have yo (i) : Yields k g (RoundLog.own l H i (sd i) (keyShown l.task w.1 i)) z₁ (o i) := by
    rw [own_eq]
    exact (yields_mapM (v := fun j => (j, Road.arcAt g s l (keyShown l.task w.1 i j) i j, Road.arcAt g s l (keyShown l.task w.1 i j) j i)) _ fun j =>
      ((arc_yields F ok law g₁ _ i j).map fun x y : PairStreams => (j, x, y)).seq (arc_yields F ok law g₁ _ j i)).bind
      ((yields_mapM (v := dithAt g s l i) _ (dithers_yields F ok law g₁)).bind (yields_pure _))
  choose own o1 o2 using fun i => own_yields (h := H) (l := l) (i := i) F ok law g₁ (sd i) (keyShown l.task w.1 i)
  refine Gives.bind ((gives_and (yields_each (yields_old (t := l.task) o1) m₁ (fun x _ z => x = (fun i => if i ∈ l.task.parties then own i else ⟨0, 0, 0⟩) ∧ z = z₁) ⟨rfl, rfl⟩)
    (yields_each (yields_old (t := l.task) yo) m₁ (fun x _ _ => x = fun i => if i ∈ l.task.parties then o i else ⟨0, 0, 0⟩) rfl)).mono ?_)
  rintro _ m₂ _ ⟨⟨rfl, rfl⟩, e⟩
  have eo (j) (hj : j ∈ l.task.parties) : own j = o j := by simpa only [if_pos hj] using congrFun e j
  refine Gives.pure ⟨g₁, gr, or_iff_not_imp_left.2 fun n => ⟨o, replayed_of fun i hi => ?_, fun _ => rfl, ⟨keyShown l.task w.1, fun i hi j hj => ?_⟩,
    fun i r c hc => ?_, fun j hj a ha => ?_⟩⟩
  · obtain ⟨i₀, h₀, min⟩ := l.task.parties.exists_min_image (differs l.task H o) ⟨i, hi⟩
    have := List.filter_eq_nil_iff.1 (not_not.1 (not_or.1 n).1) i₀ (mem_olds.2 h₀)
    rw [e, decide_eq_true_eq, not_and', differs_old h₀] at this
    have := this fun j hj => by rw [differs_old hj]; exact min j hj
    have := min i hi; simp only [H] at *; omega
  · have k := List.idxOf_lt_length_of_mem hj
    have hv := fd.1 i (mem_olds.2 hi); simp only [v, decide_eq_true_eq, not_or, not_not] at hv
    have eq (a b) (ha : a ∈ l.task.parties) (hb : b ∈ l.task.partners a) (hb' : b ∈ l.task.parties) (lt : a < b) : keyShown l.task w.1 a b = keyShown l.task w.1 b a := by
      have := List.filterMap_eq_nil_iff.1 fd.2 (a, b) (List.pair_mem_product.2 ⟨mem_olds.2 ha, mem_olds.2 hb'⟩)
      simpa [lt, hb] using this
    have oj := (mem_others_iff (l := { l with party := i }) b.1).1 (Keep.partners_sub (l := { l with party := i }) b.1 hj)
    have hj' : j ∈ l.task.parties := by simpa [b.old.new] using oj.2
    refine ⟨?_, ?_, ?_, by simp only [o, lookup_map _ hj, Option.getD_some]; rfl⟩
    · have lt : many l.task i + (l.task.partners i).idxOf j < (cutShow l.task w.1 i).length := by rw [cutShow, (long i hi).1]; omega
      rw [keyShown, List.getD_eq_getElem _ _ lt]; exact (long i hi).2 _ (List.getElem_mem lt)
    · rcases lt_trichotomy i j with q | q | q
      exacts [eq i j hi hj hj' q, (oj.1 q.symm).elim, (eq j i hj' (partners_symm b hi hj) hi q).symm]
    · rw [keyHash', ← hv.2, List.getD_eq_getElem _ _ (by simpa using k), List.getElem_map, List.getElem_idxOf]
  · have hi := Find.mem_old_of_rounder r
    have hv := fd.1 i (mem_olds.2 hi); simp only [v, decide_eq_true_eq, not_or, List.any_eq_true, not_exists, not_and, not_not] at hv
    have lt : c < (sd i).length := by
      rw [List.length_take, cutShow, (long i hi).1, many, if_pos r]; omega
    refine ⟨(sd i)[c], (long i hi).2 _ (List.mem_of_mem_take (List.getElem_mem lt)), hv.1 (c, (sd i)[c])
      (List.mem_map.2 ⟨((sd i)[c], c), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt), rfl⟩), ?_⟩
    simp only [o]; rw [List.getD_eq_getElem _ _ (by simpa using lt)]; simp [s]
  · obtain ⟨-, -, a1, -, a3, a4, a5, -, -, -, a', ha', -, -, -, -, -, u7, u8, -⟩ := all j hj
    cases ha'.symm.trans ha
    rw [← eo j (mem_sdiff.1 hj).1]
    exact o2 j _ _ _ a3 a1 a4 a5 nu (fun r => by rw [len j hj, many, if_pos r]) (shown j hj).1 (shown j hj).2 ((u7 (by omega)).later gr.later)
      ((u8.1 two).later gr.later) fun q i e fd => by rw [u8.2, handedAt_append, hands_filled (fd.mono two)]
theorem reply_kin {key L} (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (b : Batch t) {y : Road.Flown G} {word c m₁ f₁}
    (H : Holding g t h y word) (R : Road.Ready g y.1 t h key y.2.1 c L m z) (fly : (t.plan.party t i).after (gots (h ++ [y])) = .send m₁ f₁) :
    Gives k g (ByteBlame.gather (y.next g) y.2.2.1 false fun j => .reply (c j) y.2.2.1.common (y.2.2.1.own j)) m z fun w _ z' => Grown g z z' ∧
      (¬ (ByteBlame.sortMessages (y.next g) w.1 fun j d => (parts (y.next g) j d).isSome).Nonempty → ∀ j ∈ t.parties \ G.corrupt, ∀ l' ∈ z'.1.links[c j]?, l'.first = (L j).first) := by
  obtain rfl := H.task
  have early : y.1.n ≠ lockAt y.1.task := by
    have := ((F.staged G _ ok.1 b).fly i _ _ _ (gots_eq ▸ fly)).2.1; have := H.n; simp at *; omega
  refine (gather_rule (l := y.next g) (x := fun j => .reply (c j) y.2.2.1.common (y.2.2.1.own j)) F ok law hz false (fun j => [c j]) (fun _ => True)
    (fun j z => z.1.links[c j]? = some (L j) ∧ Road.Waits g y.1.task h j (L j) z)
    (fun j w _ z => Road.Blames y.1.task j w ∨ ∃ l', Road.Kin (L j) l' ∧ Sent' g y.1.task (h ++ [y]) j (y.next g) (c j) w l' z)
    (apart_links (fun j hj => ⟨(R.waits j hj).1, (R.waits j hj).2.1, (R.written.wrote j hj).1⟩) fun _ _ u => (List.mem_singleton.1 u).symm)
    (fun j _ _ _ _ gr sp u => have := sp _ (List.mem_singleton_self _); ⟨(this _ u.1).1, u.2.keep u.1 gr this⟩)
    (fun _ _ _ _ _ _ _ gr sp u => u.imp_right fun ⟨l', a, u⟩ => ⟨l', a, u.keep gr (sp _ (by simp))⟩)
    (fun j hj z₁ w z₂ g₁ _ gr gr' _ u mk => ⟨trivial, seat_step F ok law g₁ gr' b H (R.written.grown gr) hj u.1 (R.open rfl early hj) u.2 fly mk, nofun⟩)
    (fun j hj _ u => .inr ((mutes u.1 (R.written.wrote j hj).1 ((R.written.wrote j hj).2.1.t ▸ b)).1 _ _)) trivial fun j hj => ⟨(R.waits j hj).2.1, (R.waits j hj).2.2.2⟩).mono fun w m' z' ⟨_, _, gr, _, said, hd, post⟩ => ⟨gr, fun n j hj l' e => ?_⟩
  obtain ⟨l₂, a, _, -, u, -⟩ := ((post j hj).1.resolve_left fun u => (taken_honest hd n hj).2.1 u.1).resolve_left (taken_honest hd n hj).2.2
  cases u.symm.trans e; exact a.first
def StartsFirst : Prop := Road.Each fun G k g => ∀ (l : Link G) data m z, Good k g z →
  Gives k g (ByteBlame.gather l {} true fun j => .start j data) m z fun w _ z' => ¬ (ByteBlame.sortMessages l w.1 fun j d => (parts l j d).isSome).Nonempty →
    ∀ j, Least l.task j → ∀ l' ∈ z'.1.links[w.2 j]?, l'.first = (wd z.2).runs.length
def RepliesFirst : Prop := Road.Each fun G k g => ∀ (t : Task G) key (y : Road.Flown G) word c L i s f m z, Good k g z → Batch t →
  Holding g t [] y word → Road.Ready g y.1 t [] key y.2.1 c L m z → (t.plan.party t i).after (gots [y]) = .send s f →
  Gives k g (ByteBlame.gather (y.next g) y.2.2.1 false fun j => .reply (c j) y.2.2.1.common (y.2.2.1.own j)) m z fun w _ z' =>
    ¬ (ByteBlame.sortMessages (y.next g) w.1 fun j d => (parts (y.next g) j d).isSome).Nonempty → ∃ I, Under t [y] (y.next g).sid L I z'.2
def EarlyM : Prop := Road.Each fun G k g => ∀ N (S : List (Party G)) key K i roster name m z ω, let t : Task G := .batch S.toFinset key K
  Good k g z → Tied z.2 → S = S.toFinset.sort (· ≤ ·) → Batch t → Find.Few t → i ∈ t.signers →
  (∀ key', Keep.Held z.1 key' name key.committee → key'.rho = key.rho → key'.t = key.t → key' = key) →
  let p := taskOf S K roster name (hashOf g "key" (keyInput g key))
  GivesM k g N (Finding.mark .begin >>= fun _ => earlyM key (encode p) (t.plan.party t i)
    { party := i, task := t, parts := p, runBelow := .inl 0, first := 0, keys := 0 } [] {} {} 0) m z ω
    fun e _ z' ω' => Road.Bad g (key, []) z' ∨ Out g N z' ω' ∨ ∀ y ∈ e.getLeft?, y.Nonempty
end MoulinMajority.WithoutKeyFile.Gate.Empty
