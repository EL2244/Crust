import MoulinMajority.Adaptive.OnBytes.Witness.Runs.TieReply
import MoulinMajority.Proof.ByteApart
/-! # Starts, committees and requests, on both wires -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {σ : Type} {Q : Keep G} {L : ActS G σ} {act' : ActA G σ} {mover : σ → Party G} {kind : σ → ℕ} {Fr : ℕ → Bytes → Prop}

/-- A start after the choice of the task. -/
def tailS {G : MoulinMajority.Setup} (k : MoulinMajority.Kit G) (j : MoulinMajority.Party G) (s : MoulinMajority.Wires G) (parts : List Bytes) (version : Bytes) (t : MoulinMajority.Task G)
    (keys : MoulinMajority.Party G → ℕ) : MoulinMajority.W G Bytes := do
  MoulinMajority.need' (version = text "moulin-m-1")
  let c ← MoulinMajority.down .count
  let .sent b ← MoulinMajority.down (.start j t) | failure
  let l : MoulinMajority.Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
  MoulinMajority.down (.sec .source)
  let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
    let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (3 + 1568 * (G.point i - 1))).take 1568
    MoulinMajority.need' (k.K.key key)
    let some y ← MoulinMajority.down (.sec (.enc (if i ∈ G.corrupt then .inr key else .inl (k.host i)))) | failure
    pure (i, y)
  if t.attempts = 0 then MoulinMajority.down (.sec .source)
  let nonce ← MoulinMajority.down (.sec .nonce)
  let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => MoulinMajority.down (.sec .seed)
  let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
  modify fun s => { s with links := s.links ++ [l] }
  l.put s.links.length (.sent b)
def tailA (k : Kit G) (j : Party G) (s : Wires G) (parts : List Bytes) (version : Bytes) (t : Task G) (keys : Party G → ℕ) : W G Bytes := do
  need' (version = text "moulin-m-1")
  let c ← down .count
  let .sent b ← down (.start j t) | failure
  let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
  down (.sec (.source (k.host j)))
  let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
    let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (3 + 1568 * (G.point i - 1))).take 1568
    need' (k.K.key key)
    let some y ← down (.sec (.enc (if i ∈ s.fallen then .inr key else .inl (k.host i)))) | failure
    pure (i, y)
  if t.attempts = 0 then down (.sec (.source (k.host j)))
  let nonce ← down (.sec .nonce)
  let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => down (.sec .seed)
  let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
  modify fun s => { s with links := s.links ++ [l] }
  l.put s.links.length (.sent b)
theorem top_attempts (t : MoulinMajority.Task (S0 G)) : (upT t).attempts = t.attempts := by cases t <;> rfl
theorem top_seeds (t : MoulinMajority.Task (S0 G)) (j : Party G) :
    (if j ∈ (upT t).rounders then (upT t).candidates else 0) = if j ∈ t.rounders then t.candidates else 0 := by cases t <;> rfl

variable (T : Tied L act' mover kind Fr)
include T
theorem al_begin (j : Party G) (t : MoulinMajority.Task (S0 G)) (n : ℕ) {J : σ → Prop} {k : MoulinMajority.Response (S0 G) → MoulinMajority.W (S0 G) Bytes} {k' : Response G → W G Bytes}
    (h₁ : k .quiet = failure) (h₂ : ∀ i, k (.complaint i) = failure) (h₃ : ∀ a b, k (.disclosed a b) = failure)
    (u : ∀ b, Al Q L act' (fun s => mover s = j ∧ kind s = n) J Eq (k (.sent b)) (k' (.sent (upM b)))) :
    Al Q L act' (kind · = n) J Eq (MoulinMajority.down (.start j t) >>= k) (down (.start j (upT t)) >>= k') := by
  intro w w' z a w₁ z₁ r i ⟨y, z₀, c₁, c₂⟩
  change MoulinMajority.Approvals.Path _ (k y w) _ _ _ at c₂
  rcases y with _ | b | i | ⟨x, y⟩
  · rw [h₁] at c₂; cases c₂.1
  · obtain ⟨d₁, m₁, m₂⟩ := T.start j t z b z₀ c₁
    obtain ⟨a', w₁', d, m⟩ := u b w w' z₀ a w₁ z₁ r ⟨m₁, m₂.trans i⟩ c₂
    exact ⟨a', w₁', ⟨_, _, d₁, d⟩, m⟩
  · rw [h₂] at c₂; cases c₂.1
  · rw [h₃] at c₂; cases c₂.1
theorem al_wave (e ts msg) {k : MoulinMajority.Response (S0 G) → MoulinMajority.W (S0 G) Bytes} {k' : Response G → W G Bytes}
    (h₁ : k .quiet = failure) (h₂ : ∀ i, k (.complaint i) = failure) (h₃ : ∀ a b, k (.disclosed a b) = failure)
    (u : ∀ b, Al Q L act' (fun _ => True) (fun _ => True) Eq (k (.sent b)) (k' (.sent (upM b)))) :
    Al Q L act' (fun _ => True) (fun _ => True) Eq (MoulinMajority.down (.sign e ts msg) >>= k) (down (.sign e ts msg) >>= k') := by
  intro w w' z a w₁ z₁ r i ⟨y, z₀, c₁, c₂⟩
  change MoulinMajority.Approvals.Path _ (k y w) _ _ _ at c₂
  rcases y with _ | b | i | ⟨x, y⟩
  · rw [h₁] at c₂; cases c₂.1
  · obtain ⟨a', w₁', d, m⟩ := u b w w' z₀ a w₁ z₁ r trivial c₂
    exact ⟨a', w₁', ⟨_, _, T.sign e ts msg z b z₀ c₁, d⟩, m⟩
  · rw [h₂] at c₂; cases c₂.1
  · rw [h₃] at c₂; cases c₂.1
theorem al_tail (K : Kem) (m pairs r) (j : Party G) (n : ℕ) {s s'} (rs : Rel Q s s') (parts version) (t : MoulinMajority.Task (S0 G)) (keys) (plain : t.slots = 0)
    (hQ : ∀ ν sent, (t.attempts = 0 → Fr n ν) → Q j t parts ν sent) :
    Al Q L act' (kind · = n) (kind · = n) Eq (tailS (G := S0 G) ⟨K, id, m⟩ j s parts version t keys) (tailA ⟨K, id, pairs, r⟩ j s' parts version (upT t) keys) := by
  obtain ⟨armed, just, sec⟩ := T.sec
  let I (s : σ) : Prop := mover s = j ∧ kind s = n ∧ armed s
  have st : Steady mover kind armed I := fun s s' i m k a => ⟨m.trans i.1, k.trans i.2.1, a i.2.2⟩
  unfold tailS tailA
  refine (Al.need id).bind fun _ _ _ => Al.bind (R := Eq) (Al.down (x := .count) (x' := .count) fun s y s' i c =>
    let ⟨e, a⟩ := T.count s y s' c; ⟨y, e ▸ a, rfl, e ▸ i⟩) fun c c' e => ?_
  subst e
  refine al_begin T j t n rfl (fun _ => rfl) (fun _ _ => rfl) fun b => ?_
  let l₀ : MoulinMajority.Link (S0 G) := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
  have e₀ : LinkRel (fun _ _ _ _ _ => True) l₀ (upLink l₀ none none) := ⟨rfl, plain, .inl rfl, trivial⟩
  have rest (sent : List (Party G × Bytes × ℕ)) (nonce : Bytes) (f : t.attempts = 0 → Fr n nonce) : Al Q L act' I (kind · = n) Eq
      (((List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => MoulinMajority.down (.sec .seed)) >>= fun seeds =>
        (modify fun s : MoulinMajority.Wires (S0 G) => { s with links := s.links ++ [{ l₀ with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }] }) >>= fun _ =>
          MoulinMajority.Link.put { l₀ with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) } s.links.length (.sent b))
      (((List.range (if j ∈ (upT t).rounders then (upT t).candidates else 0)).mapM fun _ => down (.sec .seed)) >>= fun seeds =>
        (modify fun s : Wires G => { s with links := s.links ++ [{ upLink l₀ none none with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }] }) >>= fun _ =>
          Link.put { upLink l₀ none none with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) } s'.links.length (.sent (upM b))) := by
    rw [top_seeds]
    refine (Al.mapM_same _ fun _ _ => al_seed sec st).bind fun seeds seeds' e => ?_
    subst e
    let l₁ : MoulinMajority.Link (S0 G) := { l₀ with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
    have e₁ : LinkRel Q l₁ (upLink l₁ none none) := ⟨rfl, plain, .inl rfl, hQ _ _ f⟩
    refine Al.bind (Al.modify fun w w' r => ⟨r.pk, List.rel_append r.links (.cons e₁ .nil), r.committees, r.barred, r.stored, r.fallen⟩) fun _ _ _ => ?_
    rw [← rs.links.length_eq]
    exact (al_put sec st e₁ (audits_early (Nat.zero_lt_two)) _ (.sent b)).mono (fun _ => id) (fun _ i => i.2.1) fun _ _ => id
  refine ((al_source sec j n).mono (fun _ => id) (fun _ i => i.1) fun _ _ => id).bind fun _ _ _ =>
    Al.bind (J := I) (R := Eq) (Al.mapM_eq' id ?_ fun i _ => ?_) fun sent sent' e => ?_
  · rw [List.map_id]
    refine (congrArg (fun F : List (Field G) => (F.filter _).flatMap _) e₀.fields.1).trans ?_
    rw [List.filter_map, List.flatMap_map]
    exact congrArg₂ List.flatMap (funext fun f => up_targets f j plain) (List.filter_congr fun f _ => decide_eq_decide.2 (by rw [up_senders]))
  · rw [rs.fallen, rs.committees]
    refine (Al.need id).bind fun _ _ _ => ?_
    erw [if_neg (notMem_empty _)]
    refine (al_enc sec st (fun _ i => i.2.2) _).bind fun y y' e => ?_
    subst e
    cases y
    exacts [.failure, .pure rfl]
  subst e
  by_cases a : t.attempts = 0
  · erw [if_pos a, if_pos ((top_attempts t).trans a)]
    refine ((al_source sec j n).mono (fun _ i => ⟨i.1, i.2.1⟩) (fun _ => id) fun _ _ => id).bind fun _ _ _ =>
      (al_fresh sec st n fun _ i => i.2.1).bind fun nonce nonce' e => ?_
    obtain ⟨rfl, f⟩ := e
    exact rest sent nonce fun _ => f
  · erw [if_neg a, if_neg fun c => a ((top_attempts t).symm.trans c)]
    refine (al_nonce sec st).bind fun nonce nonce' e => ?_
    subst e
    exact rest sent nonce fun c => (a c).elim
theorem al_keyHash (n : ℕ) (key : MoulinMajority.KeyInfo) : Al Q L act' (kind · = n) (kind · = n) Eq (MoulinMajority.keyHash key) (keyHash key.up) := by
  obtain ⟨armed, just, sec⟩ := T.sec
  have st : Steady mover kind armed (kind · = n) := fun s s' i _ k _ => k.trans i
  unfold MoulinMajority.keyHash keyHash
  refine Al.bind (R := Eq) (Al.down (x := .ora (.a key.rho)) (x' := .ora (.a key.rho)) fun s y s' i c =>
    let ⟨e, a⟩ := T.ora _ s y s' c; ⟨y, e ▸ a, rfl, e ▸ i⟩) fun A A' e => ?_
  subst e
  refine (al_hash sec st _ rfl).bind fun y y' e => ?_
  subst e
  exact al_hash sec st _ rfl
theorem al_start (K : Kem) (m pairs r) (j : Party G) (n : ℕ) (d : Bytes) (hd : ∀ parts, decodeParts d = some parts → parts.getD 1 [] ≠ [4] ∧
      ∀ t ν sent, parts.getD 1 [] = [kindByte t] → (t.attempts = 0 → Fr n ν) → Q j t parts ν sent) :
    Al Q L act' (kind · = n) (kind · = n) Eq (MoulinMajority.startRun (G := S0 G) ⟨K, id, m⟩ j d) (startRun ⟨K, id, pairs, r⟩ j d) := by
  unfold MoulinMajority.startRun startRun
  refine Al.get.bind fun s s' rs => ?_
  rcases de : decodeParts d with _ | parts
  · exact .failure
  obtain ⟨no, hQ⟩ := hd parts de
  rcases parts with _ | ⟨version, _ | ⟨_ | ⟨kd, _ | _⟩, _ | ⟨_ | ⟨Kb, _ | _⟩, _ | ⟨committee, _ | ⟨listed, _ | ⟨name, more⟩⟩⟩⟩⟩⟩ <;> try exact .failure
  dsimp only
  rw [rs.committees]
  generalize hh : List.find? (fun x : ℕ × Bytes × Bytes => decide (x.2.2 = committee)) s.committees = home
  rcases home with _ | ⟨ρ, home⟩
  · exact .failure
  dsimp only [Option.map_some]
  rw [rs.stored, List.find?_map]
  generalize hs : List.find? _ s.stored = held
  generalize hs' : List.find? _ s.stored = held'
  obtain rfl : held' = held := hs'.symm.trans hs
  clear hs hs'
  have tail (t : MoulinMajority.Task (S0 G)) (keys) (plain : t.slots = 0) (e : kd = kindByte t) : Al Q L act' (kind · = n) (kind · = n) Eq
      (pure (t, keys) >>= fun x => tailS (G := S0 G) ⟨K, id, m⟩ j s (version :: [kd] :: [Kb] :: committee :: listed :: name :: more) version x.1 x.2)
      (pure (upT t, keys) >>= fun x => tailA ⟨K, id, pairs, r⟩ j s' (version :: [kd] :: [Kb] :: committee :: listed :: name :: more) version x.1 x.2) :=
    Al.bind (R := fun a a' => a = (t, keys) ∧ a' = (upT t, keys)) (.pure ⟨rfl, rfl⟩) fun a a' q => by
      obtain ⟨rfl, rfl⟩ := q
      exact al_tail T K m pairs r j n rs _ version t keys plain fun ν sent => hQ t ν sent (congrArg (fun x => [x]) e)
  unfold tailS tailA at tail
  rw [rs.committees] at tail
  have test {P : Bytes → Prop} {P' : Bytes → Prop} (key : MoulinMajority.KeyInfo) (e : ∀ y, P y → P' y) {k : Unit → MoulinMajority.W (S0 G) Bytes} {k' : Unit → W G Bytes}
      (u : Al Q L act' (kind · = n) (kind · = n) Eq (k ()) (k' ())) : Al Q L act' (kind · = n) (kind · = n) Eq
      (MoulinMajority.keyHash key >>= fun y => MoulinMajority.need' (P y) >>= k) (keyHash key.up >>= fun y => need' (P' y) >>= k') :=
    (al_keyHash T n key).bind fun y y' q => q ▸ (Al.need (e y)).bind fun _ _ _ => u
  have kb (t : MoulinMajority.Task (S0 G)) (e : kd.val = (kindByte t).val) : kd = kindByte t := Fin.ext e
  have n4 : kd.val ≠ 4 := fun e => no (congrArg (fun x => [x]) (Fin.ext e : kd = 4))
  generalize kd.val = v at kb n4 ⊢
  rcases v with _ | _ | _ | _ | _ | v
  · exact .failure
  · rcases more with _ | _
    · exact (Al.need id).bind fun _ _ _ => tail (.keygen ρ) 0 rfl (kb _ rfl)
    · exact .failure
  · rcases more with _ | ⟨y, _ | _⟩
    · exact .failure
    · rcases held' with _ | x
      · exact .failure
      · exact test (P := fun z => _ ∧ y = z) (P' := fun z => _ ∧ y = z) x.2.2.1 (fun _ => id) (tail (.batch _ x.2.2.1 ⟨Kb, 0, 0⟩) x.2.2.2 rfl (kb _ rfl))
    · exact .failure
  · rcases more with _ | ⟨new, _ | ⟨y, _ | _⟩⟩
    · exact .failure
    · exact .failure
    · rcases held' with _ | x
      · exact .failure
      conv => enter [7]; whnf
      conv => enter [8]; whnf
      generalize List.find? (fun x : ℕ × Bytes × Bytes => decide (x.2.2 = new)) s.committees = q
      rcases q with _ | ⟨ρ', _⟩
      · exact .failure
      · exact test (P := fun z => _ ∧ _ ∧ y = z) (P' := fun z => _ ∧ _ ∧ y = z) x.2.2.1 (fun _ => id) (tail (.reshare _ x.2.2.1 ρ') _ rfl (kb _ rfl))
    · exact .failure
  · exact (n4 rfl).elim
  · exact .failure
theorem al_committee (K : Kem) (m pairs r) (ρ : ℕ) (d : Bytes) : Al Q L act' (fun _ => True) (fun _ => True) Eq
    (MoulinMajority.act (G := S0 G) ⟨K, id, m⟩ (.committee ρ d)) (act ⟨K, id, pairs, r⟩ (.committee ρ d)) := by
  obtain ⟨armed, just, sec⟩ := T.sec
  have st : Steady mover kind armed (fun _ => True) := fun _ _ _ _ _ _ => trivial
  refine Al.bind Al.get fun s s' rs => Al.bind (al_hash sec st _ rfl) fun y y' e => ?_
  subst e
  refine Al.bind (Al.need fun q => ?_) fun _ _ _ => Al.bind (Al.set ⟨rs.pk, rs.links, congrArg _ rs.committees, rs.barred, rs.stored, rs.fallen⟩) fun _ _ _ => .pure rfl
  rw [rs.committees, rs.barred, rs.fallen, rs.pk]
  refine ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, fun j m => ?_⟩
  have := q.2.2.2.2.2 j m
  erw [if_neg (notMem_empty _)] at this ⊢
  exact this
theorem al_sign (K : Kem) (m pairs r) (c : ℕ) (d : Bytes) : Al Q L act' (fun _ => True) (fun _ => True) Eq
    (MoulinMajority.act (G := S0 G) ⟨K, id, m⟩ (.sign c d)) (act ⟨K, id, pairs, r⟩ (.sign c d)) := by
  obtain ⟨armed, just, sec⟩ := T.sec
  have st : Steady mover kind armed (fun _ => True) := fun _ _ _ _ _ _ => trivial
  refine Al.bind Al.get fun s s' rs => ?_
  rcases hl : s.links[c]? with _ | l
  · exact .failure
  obtain ⟨l', hl', e⟩ := forall₂_get rs.links c l hl
  rw [hl', e.1]
  generalize l'.rid = rid at e
  have e' : LinkRel Q l (upLink l rid l'.wide) := ⟨rfl, e.2⟩
  generalize l'.wide = wide at e'
  dsimp only
  have hb : (upLink l rid wide).runBelow = l.runBelow := rfl
  rw [hb]
  rcases decodeParts d with _ | _ | ⟨sid, _ | ⟨ts, _ | ⟨msg, _ | _⟩⟩⟩ <;> try exact .failure
  rcases he : l.runBelow with e₀ | e₀
  · exact .failure
  refine (Al.need id).bind fun _ _ _ => Al.bind (R := fun y y' => y'.1.length = y.1.length) (Al.down (x := .look) (x' := .look) fun s y s' _ c =>
    let ⟨e, a⟩ := T.look s y s' c; ⟨(y.1.map (·.up), y.2.map fun x => (x.1, x.2.up)), e ▸ a, List.length_map _, trivial⟩) fun y y' q => ?_
  refine al_wave T _ _ _ rfl (fun _ => rfl) (fun _ _ => rfl) fun b => (al_hash sec st _ rfl).bind fun dg dg' v => ?_
  subst v
  rw [q]
  let l₁ : MoulinMajority.Link (S0 G) := { l with runBelow := .inr y.1.length, digest := dg, start := l.n, attempts := ts.tail.length, live := 0, picks := [] }
  have e₁ : LinkRel Q l₁ (upLink l₁ rid wide) := ⟨rfl, e'.2⟩
  refine Al.bind (Al.set ⟨rs.pk, List.rel_append rs.links (.cons e₁ .nil), rs.committees, rs.barred, rs.stored, rs.fallen⟩) fun _ _ _ => ?_
  rw [← rs.links.length_eq]
  exact al_put sec st e₁ (T.audits _) _ (.sent b)
omit T
theorem get_bind_static {β : Type} (f : MoulinMajority.Wires (S0 G) → MoulinMajority.W (S0 G) β) (w) : (get >>= f) w = f w w := rfl
theorem wiresTied : WiresTied := fun G σ a a' mover kind Fr T K m pairs r Q x y x' y' w s w₁ s₁ w' mv rel c => by
  cases mv with
  | committee ρ d y => obtain ⟨_, w₁', d, e, rfl, -⟩ := al_committee T K m pairs r ρ d w w' s y w₁ s₁ rel trivial c; exact ⟨w₁', d, e, nofun⟩
  | start j d y hd => obtain ⟨_, w₁', d, e, rfl, k⟩ := al_start T K m pairs r j (kind s) d hd w w' s y w₁ s₁ rel rfl c; exact ⟨w₁', d, e, fun _ => k⟩
  | sign n d y => obtain ⟨_, w₁', d, e, rfl, -⟩ := al_sign T K m pairs r n d w w' s y w₁ s₁ rel trivial c; exact ⟨w₁', d, e, nofun⟩
  | reply n u v y same =>
    have eS (l) (h : w.links[n]? = some l) : w.answer ⟨K, id, m⟩ (.reply n u v) = l.reply ⟨K, id, m⟩ n u v w := by
      simp only [MoulinMajority.Wires.answer, MoulinMajority.act]
      refine (get_bind_static _ w).trans ?_
      simp only [h]
    have eN (h : w.links[n]? = none) : w.answer ⟨K, id, m⟩ (.reply n u v) = (failure : MoulinMajority.W (S0 G) Bytes) w := by
      simp only [MoulinMajority.Wires.answer, MoulinMajority.act]
      refine (get_bind_static _ w).trans ?_
      simp only [h]
    have eA (l) (h : w'.links[n]? = some l) : w'.answer ⟨K, id, pairs, r⟩ (.reply n u v) = l.reply ⟨K, id, pairs, r⟩ n u v w' := by
      simp only [Wires.answer, act]
      rw [w_bind_eq]
      show (match w'.links[n]? with | some l => _ | _ => _ : W G Bytes) w' = _
      rw [h]
    rcases hl : w.links[n]? with _ | l
    · rw [eN hl] at c; cases c.1
    obtain ⟨l', hl', e⟩ := forall₂_get rel.links n l hl
    rw [eS l hl] at c; rw [eA l' hl', e.1]
    obtain ⟨w₁', d, q⟩ := al_reply T K m pairs r (rid := l'.rid) (wide := l'.wide) ⟨rfl, e.2⟩ n u v w (fun x => same l x hl) rel c
    exact ⟨w₁', d, q, nofun⟩
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
