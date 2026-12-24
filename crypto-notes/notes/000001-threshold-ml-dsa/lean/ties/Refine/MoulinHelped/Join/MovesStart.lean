import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Core.Proof.Pick.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Base
import Refine.MoulinHelped.Join.PlanWireHold
import Refine.MoulinHelped.Join.ReplyKeepsCore
import Refine.MoulinHelped.Join.StartOpenTests
import Refine.MoulinHelped.Proof.Reads
open MoulinHelped
/-! # The state of the game on bytes after a start or a request to end, and the nonces of a first reply -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg Refine.Helped.Cored
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick}

def Soft (n : ℕ) (b b' : Cored.Under G) : Prop :=
  b'.1 = b.1 ∧ b'.2.1.pk = b.2.1.pk ∧ b'.2.2.1 = b.2.2.1 ∧ b'.2.2.2.length ≤ b.2.2.2.length + n
variable (k X ch) in
/-- x leaves the wire and the steps, makes at most n ciphertexts, and gives a value if total is set. -/
def Gentle (total : Prop) (n : ℕ) (x : W G α) : Prop := ∀ w b f,
  (runW k X ch x w b f).1.2 = w ∧ Soft n b (runW k X ch x w b f).2.1 ∧ (total → (runW k X ch x w b f).1.1 ≠ none)
variable {T : Prop}
theorem mild_pure {a : α} : Gentle k X ch T 0 (pure a) := fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, le_rfl⟩, fun _ => nofun⟩
theorem mild_fail : Gentle k X ch False 0 (failure : W G α) := fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, le_rfl⟩, nofun⟩
theorem mild_bind {x : W G α} {g : α → W G β} {n m} (hx : Gentle k X ch T n x) (hg : ∀ a, Gentle k X ch T m (g a)) :
    Gentle k X ch T (n + m) (x >>= g) := by
  intro w b f
  have h := hx w b f
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at h <;> obtain ⟨h1, ⟨h2, h3, h4, h5⟩, h6⟩ := h
  · exact ⟨h1, ⟨h2, h3, h4, h5.trans (by omega)⟩, fun t => absurd rfl (h6 t)⟩
  · obtain ⟨g1, ⟨g2, g3, g4, g5⟩, g6⟩ := hg a w' b' f'
    exact ⟨g1.trans h1, ⟨g2.trans h2, g3.trans h3, g4.trans h4, g5.trans (by dsimp only at h5 ⊢; omega)⟩, g6⟩
theorem Gentle.le {x : W G α} {n m} (h : Gentle k X ch T n x) (e : n ≤ m) : Gentle k X ch T m x := fun w b f =>
  let ⟨a, ⟨c, d, g, i⟩, j⟩ := h w b f; ⟨a, ⟨c, d, g, i.trans (by omega)⟩, j⟩
theorem mild_map {x : W G α} {n} (g : α → β) (hx : Gentle k X ch T n x) : Gentle k X ch T n (g <$> x) := by
  rw [map_eq_pure_bind]; exact mild_bind hx fun _ => mild_pure
theorem mild_mapM {g : α → W G β} {n} (hg : ∀ a, Gentle k X ch T n (g a)) : ∀ l : List α, Gentle k X ch T (n * l.length) (l.mapM g)
  | [] => mild_pure
  | a :: l => by
    rw [List.mapM_cons]
    exact (mild_bind (hg a) fun _ => mild_bind (mild_mapM hg l) fun _ => mild_pure).le (by simp [Nat.mul_add, Nat.add_comm])
theorem mild_each {g : α → W G β} (hg : ∀ a, Gentle k X ch T 0 (g a)) (l : List α) : Gentle k X ch T 0 (l.mapM g) :=
  (mild_mapM hg l).le (by simp)
theorem mild_sec (x : SecretCall G) (h) (hx : Cored.Plain x := by trivial) : Gentle k X ch T 0 (MoulinHelped.down (.sec x h)) := fun _ b f =>
  have := safe_keeps (k := k) (X := X) (ch := ch) x hx b.2 f
  ⟨rfl, ⟨rfl, this.2, congrArg (·.1) this.1, (congrArg (·.2.length) this.1).le⟩, fun _ => nofun⟩
theorem ring_enc (h : Party G) (r : KemState G) (f : Feed) :
    (ringAt k ch (.enc h) r f).2.1.1 = r.1 ∧ (ringAt k ch (.enc h) r f).2.1.2.length ≤ r.2.length + 1 := by
  unfold ringAt
  simp only [KemCall.answer]
  split_ifs
  · exact ⟨rfl, (List.length_append (bs := [_])).le⟩
  · exact ⟨rfl, Nat.le_add_right _ _⟩
theorem mild_enc (x : Party G ⊕ Bytes) (h) : Gentle k X ch T 1 (MoulinHelped.down (.sec (.enc x) h)) := fun _ b f => by
  refine ⟨rfl, ⟨rfl, ?_⟩, fun _ => nofun⟩
  show (safeAt k X ch (.enc x) b.2 f).2.1.1.pk = _ ∧ (safeAt k X ch (.enc x) b.2 f).2.1.2.1 = _ ∧ (safeAt k X ch (.enc x) b.2 f).2.1.2.2.length ≤ _
  obtain ⟨z, sf, rg⟩ := b
  unfold safeAt
  simp only [Safe.answer, runP_bind]
  generalize hA : (fun (q : KemCall G ⊕ Fun) (r : KemState G) (f : Feed) => _) = ans
  have one (g : Fun) : Asks (·.isRight) (.ask (.inr g) .ret : Sf G g.Ans) := .ask rfl fun _ => .ret
  have asks : Asks (·.isRight) (sf.next true 32 : Sf G _) := by
    refine Asks.map ?_ _
    split
    exacts [Asks.bind (.draw fun _ => .ret) fun _ => (one _).bind fun _ => .ret, .ret]
  have a1 : (runP ch ans (sf.next true 32) rg f).2.1 = rg :=
    asks.keepsP (I := (· = rg)) (by subst hA; rintro (_ | _) r f a e; exacts [Bool.noConfusion a, e]) rg f rfl
  have a2 : (runP ch ans (sf.next true 32 : Sf G _) rg f).1.2.pk = sf.pk := by
    refine Frame.Alw.runP (P := fun y : Bytes × Safe G => y.2.pk = sf.pk) (Frame.Alw.map (P := fun y : Safe G => y.pk = sf.pk) ?_ fun _ h => h) ch _ _ _
    split
    exacts [(Frame.Alw.any _).bind fun _ _ => (Frame.Alw.any _).bind fun _ _ => .pure rfl, .pure rfl]
  generalize runP ch ans (sf.next true 32) rg f = y at a1 a2
  obtain ⟨⟨c, s'⟩, r', f'⟩ := y
  dsimp only at a1 a2 ⊢
  subst a1
  rcases x with h' | key
  · have e : runP ch ans (Safe.ringed (.enc h')) r' f' = ringAt k ch (.enc h') r' f' := by subst hA; rfl
    have := ring_enc (k := k) (ch := ch) h' r' f'
    simp only [Sum.elim_inl]
    erw [e]
    generalize ringAt k ch (.enc h') r' f' = y at this
    obtain ⟨_ | _, _, _⟩ := y <;> exact ⟨a2, this⟩
  · exact ⟨a2, rfl, Nat.le_add_right _ _⟩
theorem mild_message (l : Link G) (b : Message G) (h : l.n = 0) : Gentle k X ch T 0 (l.message b) := by
  refine mild_map _ (mild_each (fun f => mild_bind (n := 0) (m := 0) ?_ fun x => ?_) _)
  · cases f <;> try exact mild_pure
    simp only [Link.entry, h, if_true]
    exact mild_map _ (mild_each (fun _ => by exact mild_sec _ _ trivial) _)
  · split
    exacts [mild_map _ (mild_each (fun _ => by exact mild_sec _ _ trivial) _), mild_map _ (mild_each (fun _ => by exact mild_sec _ _ trivial) _), mild_pure]

/-- A start that the wire and the steps take adds a run, at most one ciphertext for each target, and a link if it answers. -/
theorem start_state {w : Wires G} {b : Cored.Under G} {f : Feed} {j data parts t keys} (hT : testsOf X w j data = some (parts, t, keys))
    (hc : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ b.1.1.runs.length < G.maxRuns ∧ (b.1.2.share t j).isSome ∧
      (t.IsLeader j → b.1.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)) :
    let g := wireAt k X ch (.start j data) w b f
    Soft (openTargets t j).length (({ b.1.1 with runs := b.1.1.runs ++ [firstRun t j] }, b.1.2), b.2) g.2.1.2 ∧
      (g.1 = none ∧ g.2.1.1 = w ∨ g.1 ≠ none ∧ ∃ l : Link G, g.2.1.1 = { w with links := w.links ++ [l] } ∧ l.party = j ∧ l.task = t ∧ l.parts = parts ∧
        l.n = 0 ∧ l.attempts = 0 ∧ l.runBelow.isLeft) := by
  show (let y := runW k X ch (MoulinHelped.startRun k j data) w b f
    Soft _ _ y.2.1 ∧ (y.1.1 = none ∧ y.1.2 = w ∨ y.1.1 ≠ none ∧ ∃ l : Link G, y.1.2 = _ ∧ _))
  rw [opening_eq, runW_bind, runW_get]; dsimp only
  rw [open_tests, hT]; dsimp only
  have e : openRest k w j parts t keys = MoulinHelped.down .count >>= fun c => MoulinHelped.down (.start j t) >>= fun said => match said with
      | .sent b => (MoulinHelped.down (.sec .source) >>= fun _ => (openTargets t j).mapM (encOne k w) >>= fun sent =>
          (if t.attempts = 0 then MoulinHelped.down (.sec .source) else pure ()) >>= fun _ => MoulinHelped.down (.sec .nonce) >>= fun nonce =>
          (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM (fun _ => MoulinHelped.down (.sec .seed)) >>= fun seeds =>
          pure ({ party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys, nonce := nonce, seeds := seeds
                  sent := fun i => (sent.lookup i).getD ([], 0) } : Link G)) >>= fun l =>
          modify (fun s : Wires G => { s with links := s.links ++ [l] }) >>= fun _ => l.put w.links.length (.sent b)
      | _ => failure := by
    unfold openRest
    congr 1; funext c; congr 1; funext said
    cases said <;> try rfl
    simp only [LawfulMonad.bind_assoc, pure_bind]
    congr 1; funext _; congr 1; funext _
    split <;> simp only [pure_bind]
  rw [e, runW_bind, runW_count]; dsimp only
  rw [runW_bind, runW_start k X ch w b f j t hc]; dsimp only
  rw [runW_bind]
  generalize hx : (MoulinHelped.down (.sec .source) >>= _ : W G (Link G)) = x
  have hold : Wired.Hold k X ch (fun _ => True) x fun l => l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.n = 0 ∧ l.attempts = 0 ∧ l.runBelow.isLeft := by
    subst hx
    exact Wired.still_bind (fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) fun _ => Wired.still_bind (fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) fun _ =>
      Wired.still_bind (fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) fun _ => Wired.still_bind (fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) fun _ =>
      Wired.still_bind (fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) fun _ => Wired.hold_pure ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have mild : Gentle k X ch False (openTargets t j).length x := by
    subst hx
    refine (mild_bind (mild_sec _ _) fun _ => mild_bind (mild_mapM (n := 1) (fun i => ?_) _) fun _ => mild_bind (n := 0) ?_ fun _ =>
      mild_bind (mild_sec _ _) fun _ => mild_bind (mild_each (fun _ => by exact mild_sec _ _ trivial) _) fun _ => mild_pure).le (by omega)
    · refine mild_bind (n := 0) (m := 1) (by unfold need'; split; exacts [mild_pure, mild_fail]) fun _ => mild_bind (m := 0) (mild_enc _ _) fun y => ?_
      split
      exacts [mild_pure, mild_fail]
    · split
      exacts [mild_sec _ _, mild_pure]
  obtain ⟨m1, m2, -⟩ := mild w (({ b.1.1 with runs := b.1.1.runs ++ [firstRun t j] }, b.1.2), b.2) f
  have h2 := (hold w (({ b.1.1 with runs := b.1.1.runs ++ [firstRun t j] }, b.1.2), b.2) f trivial).2
  generalize runW k X ch x w _ f = y at m1 m2 h2
  obtain ⟨⟨_ | l, w'⟩, b', f'⟩ := y <;> dsimp only at m1 m2 h2 ⊢ <;> subst m1
  · exact ⟨m2, .inl ⟨rfl, rfl⟩⟩
  have hl := h2 l rfl
  rw [runW_bind, runW_modify]; dsimp only
  unfold Link.put
  rw [runW_bind, runW_modify]; dsimp only
  obtain ⟨n1, ⟨n2, n3, n4, n5⟩, n6⟩ := mild_message (k := k) (X := X) (ch := ch) (T := True) l {} hl.2.2.2.1 _ b' f'
  refine ⟨⟨n2.trans m2.1, n3.trans m2.2.1, n4.trans m2.2.2.1, n5.trans m2.2.2.2⟩, .inr ⟨n6 trivial, ?_⟩⟩
  rw [n1, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  exact ⟨_, rfl, hl⟩

/-- A request to end leaves the parties and tasks of the runs. -/
theorem stop_indexed (c : ℕ) (w : Wires G) (b : Cored.Under G) (f : Feed) : indexed (wireAt k X ch (.abort c) w b f).2.1.2.1.1 = indexed b.1.1 := by
  show indexed (runW k X ch (act k (.abort c)) w b f).2.1.1.1 = _
  simp only [act]
  rw [runW_bind, runW_get]; dsimp only
  split
  swap
  · rfl
  rename_i l _
  rw [runW_bind, runW_need]
  split_ifs
  swap
  · rfl
  dsimp only
  rw [runW_bind, runW_modify]; dsimp only
  rw [runW_bind, runW_down]; dsimp only
  have : indexed (vaultAt k X ch (.abort l) b f).2.1.1.1 = indexed b.1.1 := by
    let A : StepCall G ⊕ SecretCall G → Prop := Sum.elim (fun x => ∃ e, x = .move (.abort e)) fun _ => True
    have asks : Asks A ((Vault.abort l).answer false) := by
      have sec (x : SecretCall G) : Asks A (safely x) := .ask trivial fun _ => .ret
      simp only [Vault.answer]
      split
      · refine Asks.bind (.ask ⟨_, rfl⟩ fun _ => .ret) fun y => ?_
        split
        exacts [(((asks_mapM (fun _ => by apply sec) _).map _).map _).seq ((asks_mapM (fun _ => by apply sec) _).map _), .ret]
      · exact .ret
    refine asks.keeps (I := fun b' : Cored.Under G => indexed b'.1.1 = indexed b.1.1) ?_ b f rfl
    rintro (x | x) s f a i
    · obtain ⟨e, rfl⟩ := a
      show indexed (coreAt X ch (.move (.abort e)) s.1 f).2.1.1 = _
      rw [coreAt_stop]
      rcases h : s.1.1.runs[e]? with _ | a
      exacts [i, (indexed_set (b := { a with wait := none }) h rfl rfl rfl).trans i]
    · exact i
  split <;> exact this

theorem pieces_even (n : ℕ) : ∀ (m : ℕ) (d : Bytes), pieces (List.replicate m n) d = (List.range m).map fun i => (d.drop (n * i)).take n
  | 0, _ => rfl
  | m + 1, d => by
    rw [List.replicate_succ, pieces, pieces_even n m, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def, Nat.mul_add, Nat.add_comm]
/-- The common part of a first reply is the list of nonces. -/
theorem first_nonces' {l : Link G} {c p : Bytes} {x : Cut G} (hx : l.cut c p = some x) (hn : l.n = 0) (h0 : l.attempts = 0)
    (nd : (l.task.partyList ++ l.task.receiverList).Nodup) :
    (l.task.partyList ++ l.task.receiverList).map x.bytes = (List.range (c.length / 64)).map fun i => (c.drop (64 * i)).take 64 := by
  have hf : l.fields = l.task.rounds.getD 0 [] := by unfold Link.fields; rw [if_pos h0, hn]
  have cs : (l.fields.flatMap fun f => (((f.senders l.task).map some ++ [none]).zip (f.common l.task)).map (f, ·)) =
      (l.task.partyList ++ l.task.receiverList).map fun j => (Field.nonces, some j, ([], 64)) := by
    have z (L : List (Party G)) : (L.map some ++ [none]).zip (L.map fun _ => (([], 64) : Form × ℕ)) = L.map fun j => (some j, ([], 64)) := by
      induction L with
      | nil => rfl
      | cons a L ih => simpa using ih
    rw [hf]
    rcases l.task with ρ | ⟨S, key, ⟨K, _ | k, w, T⟩⟩ | ⟨S, key, ρ⟩ <;>
      simp only [Task.rounds, List.cons_append, List.getD_cons_zero, List.flatMap_cons, List.flatMap_nil, Field.senders, Field.common, z,
        List.zip_nil_right, List.map_nil, List.append_nil, List.map_map] <;> rfl
  unfold Link.cut at hx
  simp only [Option.bind_eq_bind, Option.pure_def, cs] at hx
  generalize l.task.partyList ++ l.task.receiverList = L at nd hx ⊢
  rcases h1 : cutBy _ c with _ | p1 <;> rw [h1] at hx <;> simp only [Option.bind_none, Option.bind_some] at hx
  · cases hx
  rcases h2 : cutBy _ p with _ | p2 <;> rw [h2] at hx <;> simp only [Option.bind_none, Option.bind_some] at hx
  · cases hx
  cases hx
  unfold cutBy at h1
  dsimp only at h1
  split_ifs at h1 with hc
  cases h1
  have e : ((L.map fun j => (Field.nonces (G := G), some j, (([], 64) : Form × ℕ))).map (·.2.2)).map (fun x => x.1.size + x.2) = List.replicate L.length 64 := by
    simp [List.map_map, Function.comp_def, Form.size]
  rw [e, pieces_even] at hc ⊢
  have len : c.length = 64 * L.length := by
    have h := hc.2
    rw [← hc.1, List.length_flatten]
    have : ∀ y ∈ (List.range L.length).map fun i => (c.drop (64 * i)).take 64, y.length = 64 := fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      have := (List.forall₂_iff_get.1 h).2 i (by simpa using hi) hi
      simpa [Form.size] using this.1
    rw [List.map_congr_left (g := fun _ => 64) this, List.map_const', List.sum_replicate]; simp [Nat.mul_comm]
  rw [len, Nat.mul_div_cancel_left _ (by norm_num)]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_map] at h₁
  simp only [List.getElem_map, List.getElem_range, Cut.bytes, Cut.listed, List.map_map]
  rw [List.find?_eq_some_iff_getElem.2 ⟨?_, i, by simpa using h₁, rfl, fun j hj => ?_⟩]
  · simp
  · simp
  · simp only [List.getElem_zip, List.getElem_map, Function.comp]
    simp [nd.getElem_inj_iff, hj.ne]
end Refine.Helped
