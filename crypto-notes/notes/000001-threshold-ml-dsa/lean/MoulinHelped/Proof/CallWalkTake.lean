import MoulinHelped.Proof.CallWireRun
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup} {α β : Type} {k : Kit G} {g : Fix'} {z z' : St G} {l l' : Link G} {s s' : HiddenStore G}

variable (g) in
structure Written (l : Link G) (M : Party G → Parts G) (L : Party G → Link G) (z : St G) : Prop where
  wrote : ∀ i ∈ l.task.parties \ G.corrupt, (L i).party = i ∧ Like l (L i) ∧ (L i).fields = l.fields ∧ Wrote g (sh z.2) (L i) (L i).last (M i)
  paired : 1 ≤ l.n → ∀ i ∈ l.task.parties \ G.corrupt, ∀ j ∈ l.task.parties \ G.corrupt, i ≠ j → ∃ c, pairOf (sh z.2) (L i) j = some c ∧ pairOf (sh z.2) (L j) i = some c
  picks : ∀ i ∈ l.task.parties \ G.corrupt, ∀ j ∈ l.task.parties \ G.corrupt, (L i).picks = (L j).picks
theorem Written.grown {M L} (h : Written g l M L z) (e : Grown g z z') : Written g l M L z' :=
  ⟨fun i hi => let u := h.wrote i hi; ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.later e.later⟩, fun n i hi j hj ne =>
    (h.paired n i hi j hj ne).imp fun _ u => ⟨get_of_prefix e.later.pairs u.1, get_of_prefix e.later.pairs u.2⟩, h.picks⟩

variable {cs ps ps'} {common : Bytes}
theorem heardAs_like (h : Like l l') (w w' : Wires G) : let r := heardAs g l ⟨cs, ps⟩ common w; let r' := heardAs g l' ⟨cs, ps'⟩ common w'
    r' = { r with nonces := r'.nonces } ∧ (l.n ≠ 0 → r' = r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases l; cases l'; dsimp only at *; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨rfl, fun n => ?_⟩
  simp only [heardAs, took, Link.common, Nat.add_eq_right, n, false_and, if_false]
  rfl
theorem next_like (h : Like l l') : Like (next g l ⟨cs, ps⟩ common) (next g l' ⟨cs, ps'⟩ common) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases l; cases l'; dsimp only at *; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem moved_still {z z' : GameState G} (e : z'.2.runs.length = z.2.runs.length) : Like l (Keep.moved l z z') := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩ <;> simp [Keep.moved, e]
theorem Batch.old {t : Task G} (b : Batch t) : t.Batch := ⟨b.1, b.form⟩
theorem Batch.news {t : Task G} (b : Batch t) : t.receiverList = [] := by rw [Task.receiverList, b.old.new, sort_empty]
theorem moved_number {z z' : GameState G} {x common} (b : Batch l.task) (h : Like (Keep.moved (next g l x common) z z') l') :
    l'.task.number = l.task.number := by
  have : l'.task.receivers = ∅ := by rw [h.t]; simp only [Keep.moved]; split_ifs; exacts [(Task.after_new _).trans b.old.new, b.old.new]
  funext j; simp [Task.number, this, b.old.new]
def cutOf (l : Link G) (v : View G) : Cut G := (l.cut v.common (v.own l.party)).getD ⟨[], []⟩
theorem seen_audit (y) : seen g s "audit" y = audits g (encode y) := by
  rw [seen, HiddenStore.ask, List.find?_eq_none.2 (by simp)]; rfl
theorem heard_cases {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {r : Broadcast G} {p : Private G} {f s b} (hk : a.wait = some f)
    (hl : a.log.head? = some (s, b)) (own : s.lists → (if s.spread then p.received false else r.list) a.party = b.entry a.party) :
    a.heard r p = some (.inr (f r (if s.spread then p.received false else r.list))) ∨ ∃ i ∈ p.spoiled, a.heard r p = some (.inl (.complaint i)) := by
  simp only [Run.heard, Run.take, hk, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  rw [if_neg fun h => h.2 (own h.1)]
  generalize e : (Finset.min _ : WithTop (Party G)) = o
  rcases o with _ | i
  · exact .inl rfl
  · obtain ⟨-, h⟩ := mem_filter.1 (mem_of_min e)
    refine .inr ⟨i, h.resolve_right fun u => ?_, rfl⟩
    refine u.2.elim id fun u => ?_
    revert u; cases s.spread <;> intro u
    · exact u (i, a.transcript, fun _ => r.list i) (List.mem_flatMap.2 ⟨i, by simp, by simp⟩) ⟨rfl, rfl, rfl⟩
    · exact u (i, a.transcript, fun _ => p.received false i) (List.mem_flatMap.2 ⟨i, by simp, by simp⟩) ⟨rfl, rfl, rfl⟩
variable (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
theorem takes {M L word given} (b : Batch l.task) (hi : l.party ∈ l.task.parties) (n0 : l.n = 0 → l.attempts = 0) (ns : l.attempts = 0 ∨ l.fast = false) (fit' : Fitted l M) (wf : WordFits l word)
    (W : Written g l M L z) (spread : ∀ name y, l.fields = [.batched name y] → ∀ i ∈ l.task.parties \ G.corrupt, ∀ j ∈ l.task.parties,
      (L i).last.entry j = codeword l.task.f (M i).toCoordinator (G.point j)) {j c y} (hj : j ∈ l.task.parties \ G.corrupt) (at' : z.1.links[c]? = some (L j))
    (op : (L j).isOpen) (mk : Makes k g (.reply c (formReply l M word given).common ((formReply l M word given).own j)) z y z') :
    let v := formReply l M word given; let x₀ := cutOf l v
    ∃ ps bad l' said, let x : Cut G := ⟨x₀.cs, ps⟩
    (L j).cut v.common (v.own j) = some x ∧ bad ⊆ l.task.parties.erase j ∩ G.corrupt ∧
    Like (Keep.moved (next g l x₀ v.common) z.2.1.1 z'.2.1.1) l' ∧ Kin (L j) l' ∧
    let r := heardAs g (L j) x v.common z.1; let p : Private G := ⟨fun _ => none, (L j).received x, bad⟩
    (∀ f ∈ l.fields, Pure.Lists f → j ∈ f.senders l.task → r.list j = cut (Form.span (f.entry l.task j)) ((L j).last.entry j)) ∧
    (∀ name f, l.fields = [.echo name l.task.partyList l.task.partyList f []] → r.list = fun j => if j ∈ l.task.parties then pointsOf l M False j else 0) ∧
    (∀ name y, l.task.slots = 0 → l.fields = [.batched name y] → ∀ i ≠ j, p.received false i = codeword l.task.f (M i).toCoordinator (G.point j)) ∧
    (L j).runBelow.elim (fun e => ∃ named d v, Keep.Moves g (.reply e r { p with named := named } d v) z.2.1.1 said z'.2.1.1 ∧
      (l.n = 0 → Arcs g (sh z'.2) { l' with task := l.task } named) ∧ (l.n = 1 → Diths g (sh z'.2) { l' with task := l.task } d))
      (fun e => if (L j).fast then ∃ x, Keep.Moves g (.fastNext e r x) z.2.1.1 said z'.2.1.1 else Keep.Moves g (.next e r p) z.2.1.1 said z'.2.1.1) ∧
    l'.runBelow = (Keep.moved (L j) z.2.1.1 z'.2.1.1).runBelow ∧ (l'.live = (Keep.moved (L j) z.2.1.1 z'.2.1.1).live ∧ l'.picks = pickedAt l' (lt z'.2)) ∧
    l'.taken = (fit G.point l.task.parties l.task.f r.list).elim 0 (fun y => (List.range l'.live).countP fun n => (y 0 n).1 = 1) ∧
    Put g l' c (Link.deposits { l' with n := l.n + 1, task := l.task } said) y z' := by
  intro v x₀
  obtain ⟨cs, all⟩ := F.cuts G g l M word given ok.1 b fit' wf
  obtain ⟨ps₀, c₀, -⟩ := all l rfl rfl rfl hi
  have e₀ : x₀ = ⟨cs, ps₀⟩ := by simp only [x₀, cutOf, v, c₀, Option.getD_some]
  obtain ⟨w1, w2, w3, w4⟩ := W.wrote j hj
  obtain ⟨ps, c1, c2, c3, c4, c5, c6⟩ := all (L j) w2.t w2.n w3 (w1.symm ▸ (mem_sdiff.1 hj).1)
  rw [w1] at c1 c2 c3 c4 c6
  obtain ⟨fm, hm, bad, l', said, r1, r2, r3, r4, r5⟩ := F.replies G k g ok law c _ _ z y z' (L j) _ hz at' op (w2.t ▸ b) c1
    (fun e he => (c2 _ w4 e (w1 ▸ he)).1) mk
  obtain rfl : fm = none := hm.long (ns.elim (fun t0 => by
    have r := (hz.1.2 (L j) (List.mem_of_getElem? at')).2
    rcases e : (L j).runBelow with e' | e' <;> rw [e] at r
    · exact r.2.1.1.2
    · obtain ⟨_, -, -, -, d, -⟩ := r; simpa [kindOf, w2.tries, t0] using d.2.1.2) w2.short.trans)
  rw [sealedAt_next] at r2
  rw [e₀]
  refine ⟨ps, bad, l', said, c1, fun i hi => ?_, (moved_like (next_like w2)).trans r2, r3, fun f hf u v => ?_, fun name f e => c5 _ _ _ _ e rfl _,
    fun name y k0 e => c6 name y k0 e, ?_, w2.n ▸ w2.t ▸ r5⟩
  · obtain ⟨e, he, rfl, tg, n⟩ := r1 i hi
    obtain ⟨d1, d⟩ := c4 e he
    obtain ⟨d2, d3⟩ := d tg
    refine mem_inter.2 ⟨d2, by_contra fun hc => n ?_⟩
    have hi' := mem_sdiff.2 ⟨mem_of_mem_erase d2, hc⟩
    obtain ⟨u1, u2, u3, u4⟩ := W.wrote _ hi'
    have one : 1 ≤ l.n := Nat.pos_of_ne_zero fun h0 => by simpa [tg] using (no_tag_first h0 (n0 h0)).2 _ d1
    obtain ⟨p, p1, p2⟩ := W.paired one j hj _ hi' (ne_of_mem_erase d2).symm
    refine d3 _ (L e.1.2) (L e.1.2).last u1 (u1.symm ▸ hc) u2.t u2.n u3 ⟨u2.dg.trans w2.dg.symm, W.picks _ hi' j hj⟩ (by rw [u1]; exact u4)
      (by rw [u1]; exact p1.trans p2.symm) (mem_sdiff.1 hj).2 fun sp => ?_
    have fine := (Pure.fine_at (t := l.task) l.n l.attempts l.start l.live l.taken _ (fields_eq l ▸ one_tag d1 tg)).2.2.2
    rw [← fields_eq] at fine
    obtain ⟨⟨f, i⟩, y⟩ := e
    cases f <;> try cases sp
    rw [u1]; exact spread _ _ ((if_pos rfl).mp fine).1 _ hi' j (mem_sdiff.1 hj).1
  · obtain ⟨y, hy⟩ := c3 f hf u v
    exact (c2 _ w4 _ hy).2 _
  · rw [← w2.n, ← w2.t]; exact r4

omit F ok law hz

def Locked (κ : PrepResult G) (word : Vals) (l : Link G) (z : St G) : Prop := l.runBelow = .inl l.first ∧
  ∃ a ∈ (wd z.2).runs[l.first]?, a.party = l.party ∧ a.transcript.task = l.task ∧ a.transcript.past.length = lockAt l.task ∧ (a.transcript.reply (wordAt l.task)).word = word ∧
    ∃ s f, a.wait = some f ∧ a.log.head? = some (s, l.last) ∧ s.lists = false ∧ s.spread = false ∧ ∀ r, f r r.list = .done κ
def turned (l : Link G) : Link G := if l.task.slots = 0 then l else { l with task := l.task.afterCommit, n := 17 }
theorem turned_spec (l : Link G) : (turned l).task = l.task.afterCommit ∧ (turned l).party = l.party ∧ (turned l).sid = l.sid ∧ (turned l).attempts = l.attempts ∧
    (turned l).live = l.live ∧ (l.n = lockAt l.task + 1 → (turned l).n = 17) ∧
    ∀ z z' : GameState G, z.2.runs.length < z'.2.runs.length → Like (turned l) (Keep.moved l z z') := by
  unfold turned lockAt
  split_ifs with k0
  · refine ⟨(Task.after_plain k0).symm, rfl, rfl, rfl, rfl, id, fun z z' _ => ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩⟩ <;> simp [Keep.moved, k0]
  · refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun z z' e => ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩⟩ <;> simp [Keep.moved, k0, e]
def rest (t : Task G) (i : Party G) (key : KeyInfo) (word : Vals) (κ : PrepResult G) (l : Link G) (v : View G) (c : Party G → ℕ) (n : ℕ) :
    Coordinator G (Option (Finding G) × Bool) := do
  match ← coordAfterCommit t.partyList (openMaskedKey t.afterCommit i key word κ.revealed) l v (fun j => .reply (c j) v.common (v.own j)) false false c none with
  | .inr (some p, l, c) => signingSessions l t.partyList c n p false
  | y => pure (y.getLeft?, false)
end MoulinHelped.ByteBlame.Road
