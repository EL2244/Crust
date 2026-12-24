import Shamir.Protocol.Order
import Shamir.Protocol.Basic
/-! What has been seen does not depend on later messages. -/
namespace Faest.Shamir.Causal
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
open Order
variable {n : Nat} {G : Committee n}

theorem worth_congr {F F' : Full G} (laws : G.scheme.Laws) (few : F.corrupt.size ≤ G.scheme.d) (c : F'.corrupt = F.corrupt)
    {x y : Sharing n G.ν} (h : ∀ i, F.corrupt i = false → y i = x i) : F'.worth y = F.worth x := by
  have L := laws.sets (firstHonest F.corrupt (n - G.scheme.d)) (Full.H_size (F := F) laws few)
  simp only [Full.worth, Full.H, c]
  congr 1; funext i p
  simp only [Scheme.recovered, Table.eval]
  congr 1; funext j; congr 1; funext q
  cases e : firstHonest F.corrupt (n - G.scheme.d) j
  · simp [L.recoverReads i p j q e, times]
  · rw [h j (by simp [firstHonest] at e; exact e.1)]

theorem extract_congr (laws : G.scheme.Laws) {inputs u u'} {corrupt : Members n} (few : corrupt.size ≤ G.scheme.d) {st st' : Fin n → Streams n}
    {a b : Sent n} (hs : ∀ c i, corrupt c = true → st' i (.share c i) = st i (.share c i))
    (hm : ∀ c i, corrupt c = true → corrupt i = false → G.link (.input (inputBits inputs) u') c i = true → (b c i).getD 0 [] = (a c i).getD 0 []) :
    extract G inputs u corrupt st' b = extract G inputs u corrupt st a := by
  funext x
  simp only [extract]
  refine List.map_congr_left fun y _ => ?_
  cases c : corrupt (G.roles.owner x y)
  · simp only [Bool.false_and]
  simp only [Bool.true_and]
  refine congrArg K.bit (worth_congr laws few rfl fun i (hi : corrupt i = false) => ?_)
  have ne : G.roles.owner x y ≠ i := fun e => by simp [e] at c; simp [c] at hi
  simp only [Full.state, Me.update, Full.op, opAt, List.getD_cons_zero]
  split
  · funext p
    have hm' := hm _ _ c hi
    change G.link (.input (inputBits inputs) u) _ _ = true → _ at hm'
    simp only [Source.inputShare, Source.dealt, Source.read, Full.source, Full.messageOf, c, ite_true, Full.got, Full.op, opAt,
      List.getD_cons_zero, hs _ _ c, Committee.place, List.take_zero, List.countP_nil]
    by_cases l : G.link (.input (inputBits inputs) u) (G.roles.owner x y) i = true
    · simp only [l, ite_true, hm' l]
    · simp only [l, Bool.false_eq_true, ite_false]
  · rfl

theorem take_follow (S : Settings n) (inputs) (L : Listing) (o o' : Bits) (before k)
    (h : ∀ op ∈ (S.opsFrom inputs before (Three.follow L o)).take k, op.isOpening = false) :
    (S.opsFrom inputs before (Three.follow L o')).take k = (S.opsFrom inputs before (Three.follow L o)).take k := by
  induction L generalizing o o' before k with
  | done => rfl
  | step i next ih =>
    simp only [Three.follow, Settings.opsFrom, List.take_append] at h ⊢
    by_cases l : k ≤ (S.ops inputs before i).length
    · simp [Nat.sub_eq_zero_of_le l]
    have z : i.opens = [] := by
      cases i with
      | opening x =>
        have := h (.opening x (openedBefore before) (S.parts before 0)) (by
          rw [List.take_of_length_le (by omega)]; simp only [Settings.ops, reveal]; split <;> split <;> simp)
        cases this
      | _ => rfl
    simp only [z, List.length_nil] at h ⊢
    exact congrArg _ (ih _ _ _ _ _ fun op m => h op (List.mem_append_right _ m))

/-- Two completed runs that differ in the messages after a, and in the output of the box if it cannot have run. -/
structure Near (F F' : Full G) (C : Choice n) (P : Program) (D : Nat) (a : Sent n) : Prop where
  good : F.Good C P D
  good' : F'.Good C P D
  corrupt : F'.corrupt = F.corrupt
  streams : F'.streams = F.streams
  input : F'.input = F.input
  sub : Sub a F.sent
  sub' : Sub a F'.sent
  out : supplied G P.inputs F.corrupt a = true → F'.out = F.out

variable {F F' : Full G} {C P D} {a : Sent n}

theorem Near.symm (h : Near F F' C P D a) : Near F' F C P D a :=
  ⟨h.good', h.good, h.corrupt.symm, h.streams.symm, h.input.symm, h.sub', h.sub, fun s => (h.out (h.corrupt ▸ s)).symm⟩

theorem Near.take (h : Near F F' C P D a) {r i} (x : F.reach a r i) : F'.path.take (r + 1) = F.path.take (r + 1) := by
  by_cases s : supplied G P.inputs F.corrupt a = true
  · rw [h.good.path, h.good'.path, h.out s]
  have no : ∀ op ∈ F.path.take (r + 1), op.isOpening = false := fun op m => by
    obtain ⟨u, l, rfl⟩ := List.getElem_of_mem m
    have l' : u < F.path.length ∧ u ≤ r := by simp at l; omega
    refine Bool.eq_false_iff.2 fun o => s (opening h.good (r := u) ?_ (mono l'.2 x))
    simpa [Full.op, opAt, l'.1] using o
  rw [h.good.path, h.good'.path] at *
  simp only [Choice.path, Settings.path, List.take_succ_cons] at no ⊢
  exact congrArg _ (take_follow _ _ _ _ _ _ _ fun op m => no op (List.mem_cons_of_mem _ m))

theorem Near.get (h : Near F F' C P D a) {r i} (x : F.reach a r i) : F'.path[r]? = F.path[r]? := by
  have := congrArg (·[r]?) (h.take x)
  simpa [List.getElem?_take] using this

theorem Near.op (h : Near F F' C P D a) {r i} (x : F.reach a r i) : F'.op r = F.op r := by
  simp only [Full.op, opAt, List.getD_eq_getElem?_getD, h.get x]

theorem Near.place (h : Near F F' C P D a) {r i} (x : F.reach a r i) (j k) : G.place F'.path j k r = G.place F.path j k r := by
  have := congrArg (List.take r) (h.take x)
  simp only [List.take_take, Nat.min_eq_left (Nat.le_succ r)] at this
  simp only [Committee.place, this]

theorem Near.source (h : Near F F' C P D a) {r} (e : F'.op r = F.op r) (i) : F'.source r i = F.source r i := by
  simp only [Full.source, h.streams, h.input, e]

theorem getD_prefix {α : Type} {a b : List α} (h : a <+: b) {k} (l : k < a.length) (d) : b.getD k d = a.getD k d := by
  obtain ⟨t, rfl⟩ := h; simp [List.getElem?_append_left l]

theorem Near.got (h : Near F F' C P D a) {r i} (x : F.reach a (r + 1) i) {c} (hc : F.corrupt c = true) : F'.got r c i = F.got r c i := by
  simp only [Full.got, h.op x.1, h.place x.1]
  split
  · next l =>
    have := x.2.2.2 c l
    rw [ite_eq_left hc] at this
    rw [getD_prefix (h.sub c i) this, getD_prefix (h.sub' c i) this]
  · rfl

theorem readKey_unlinked {op : Op n} {j i} (ne : j ≠ i) (l : ¬ G.link op j i = true) (m) : readKey (G.keys op j i) m = fun _ => 0 := by
  have : G.keys op j i = [] := by simpa [Committee.link, ne] using l
  funext key; simp [readKey, this]

theorem static_update {m m' : Me G} {op} (s : Static op) (ib ib') (e : m'.share = m.share ∧ m'.pub = m.pub) :
    (m'.update op ib').share = (m.update op ib).share ∧ (m'.update op ib').pub = (m.update op ib).pub := by
  cases op <;> simp only [Static] at s <;> try subst s
  all_goals simp [Me.update, Me.drawn, Op.draws, results, ordinary, named, Three.maskedOf, e.1, e.2]

theorem secrets_congr {m m' : Me G} {op : Op n} (o : op.isOpening = true) (i : m'.i = m.i) (e : m'.share = m.share ∧ m'.pub = m.pub) (j) :
    m'.secrets j op = m.secrets j op := by
  have : m'.get = m.get := by funext l p; simp only [Me.get, i, e.1, e.2]
  cases op with
  | spread op => cases op <;> first | (cases o; done) | simp only [Me.secrets, this]
  | opening => simp only [Me.secrets, this]
  | give => simp only [Me.secrets, this]
  | _ => cases o

theorem Near.message (h : Near F F' C P D a) {r} (ih : ∀ s, s ≤ r → ∀ i, F.reach a s i → F'.state s i = F.state s i) {i}
    (x : F.reach a r i) (j) : F'.message r i j = F.message r i j := by
  have hi : F.corrupt i = false := honest x
  have me : F'.me r i = F.me r i := by simp only [Full.me, h.source (h.op x), ih r (Nat.le_refl r) i x]
  have fo : F'.forces r j = F.forces r j := by simp only [Full.forces, h.op x, h.corrupt]
  simp only [Full.message, Full.messageOf, h.corrupt, hi, Bool.false_eq_true, ite_false, fo, h.op x, me]
  split
  · next f =>
    have o : (F.op r).isOpening = true := by unfold Full.forces at f; split at f <;> simp_all [Op.isOpening, Op.core]
    have out := h.out (opening h.good o x)
    have path : F'.path = F.path := by rw [h.good.path, h.good'.path, out]
    obtain ⟨s, l, st, all⟩ := before_opening h.good o
    have same : ∀ k, F.corrupt k = false → ∀ u, s ≤ u → u ≤ r →
        (F'.state u k).share = (F.state u k).share ∧ (F'.state u k).pub = (F.state u k).pub := fun k hk u h1 h2 => by
      induction h1 with
      | refl =>
        rcases st with ⟨rfl, _⟩ | ⟨l', e⟩
        · exact ⟨rfl, rfl⟩
        · rw [ih s l k (barrier e (mono l' x) hk)]; exact ⟨rfl, rfl⟩
      | step h1 ih' =>
        simp only [Full.state, Full.op, path]
        exact static_update (all _ h1 h2) _ _ (ih' (by omega))
    have sec : ∀ k l, F.corrupt l = false → F'.secret r j k l = F.secret r j k l := fun k l hl => by
      simp only [Full.secret, h.op x]
      rw [secrets_congr o (m := F.me r l) (m' := F'.me r l) rfl (same l hl r ‹_› (Nat.le_refl r))]
    have wo : ∀ k, F'.worth (F'.secret r j k) = F.worth (F.secret r j k) := fun k =>
      worth_congr h.good.laws h.good.few h.corrupt (sec k)
    have s1 := fun k => sec k i hi
    unfold Full.secret at wo s1
    simp only [h.op x, me] at wo s1
    simp only [wo, out, Full.H, h.corrupt]
  · rfl

theorem succ (F : Full G) (r i) : F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) := by rw [Full.state]; rfl

theorem of_corrupt {r i j} (c : F.corrupt i = true) : F.message r i j = F.got r i j := ite_eq_left c

theorem Near.step (h : Near F F' C P D a) (r) : ∀ s, s ≤ r → ∀ i, F.reach a s i → F'.reach a s i ∧ F'.state s i = F.state s i := by
  induction r with
  | zero => intro s l i x; obtain rfl := Nat.le_zero.1 l; exact ⟨by simpa [Full.reach, Full.Honest, h.corrupt] using x, rfl⟩
  | succ r ih =>
    intro s l i x
    rcases Nat.lt_or_eq_of_le l with l | rfl
    · exact ih s (by omega) i x
    have op := h.op x.1
    have me : ∀ j, F.reach a r j → F'.me r j = F.me r j := fun j y => by simp only [Full.me, h.source op, (ih r (Nat.le_refl r) j y).2]
    have cases (j) : j = i ∨ readKey (G.keys (F.op r) j i) = (fun _ _ => 0) ∨ F.corrupt j = true ∨ F.reach a r j := by
      by_cases e : j = i
      · exact .inl e
      by_cases l : G.link (F.op r) j i = true
      · have := x.2.2.2 j l
        by_cases c : F.corrupt j = true
        · exact .inr (.inr (.inl c))
        · exact .inr (.inr (.inr (by rwa [ite_eq_right c] at this)))
      · exact .inr (.inl (funext (readKey_unlinked e l)))
    have msg := fun j y => h.message (fun s l i y => (ih s l i y).2) (i := j) y i
    have inbox : F'.inbox r i = F.inbox r i := by
      funext j
      simp only [Full.inbox, op]
      rcases cases j with rfl | e | c | y
      · rw [msg _ x.1]
      · rw [e]
      · simp only [of_corrupt c, of_corrupt (F := F') (h.corrupt ▸ c), h.got x c]
      · rw [msg _ y]
    refine ⟨⟨(ih r (Nat.le_refl r) i x.1).1, ?_, ?_, fun j l => ?_⟩, ?_⟩
    · have := h.get x.1
      rw [List.getElem?_eq_getElem x.2.1] at this
      exact (List.getElem?_eq_some_iff.1 this).1
    · have wf : G.wellFormed (F.op r) i (F'.message r · i) = G.wellFormed (F.op r) i (F.message r · i) := by
        simp only [Committee.wellFormed]
        refine congrArg (List.all _) (funext fun j => ?_)
        cases l : G.link (F.op r) j i
        · simp only [Bool.not_false, Bool.true_or]
        have := x.2.2.2 j l
        by_cases c : F.corrupt j = true
        · simp only [of_corrupt c, of_corrupt (F := F') (h.corrupt ▸ c), h.got x c]
        · simp only [msg _ (by rwa [ite_eq_right c] at this)]
      have := x.2.2.1
      unfold Full.passes at this ⊢
      rw [op, inbox, me i x.1, wf]; exact this
    · have := x.2.2.2 j (op ▸ l)
      rw [h.corrupt, h.place x.1]
      split
      · next c => rwa [ite_eq_left c] at this
      · next c => rw [ite_eq_right c] at this; exact (ih r (Nat.le_refl r) j this).1
    · rw [succ, succ, op, inbox, me i x.1]

theorem Near.seen (h : Near F F' C P D a) : F'.seen a = F.seen a := by
  funext i r
  by_cases x : F.reach a r i
  · simp only [Full.seen, x, (h.step r r (Nat.le_refl r) i x).1, ite_true, h.get x, h.op x, h.corrupt,
      h.message (fun s l i y => (h.step r s l i y).2) x]
  · simp only [Full.seen, x, ite_false, ite_eq_right fun y => x (h.symm.step r r (Nat.le_refl r) i y).1]

end Causal

theorem extractStep : ExtractStep := fun _ I =>
  ⟨fun _ _ => Causal.extract_congr (u' := Op.compare.supply) I.laws I.few (fun c i hc => by
      have : hidden I.corrupt (.share c i) = false := by
        simp only [hidden, List.all_eq_false]; exact ⟨c, List.mem_finRange c, by simp [hc, StreamId.heldBy]⟩
      simp [Inst.streams, this]) fun _ _ _ _ _ => rfl,
   fun a b s h => Causal.extract_congr (u' := Op.compare.supply) I.laws I.few (fun _ _ _ => rfl) fun c i hc hi l => by
      have := List.all_eq_true.1 (List.all_eq_true.1 h c (List.mem_finRange c)) i (List.mem_finRange i)
      refine Causal.getD_prefix (s c i) ?_ _
      cases z : a c i <;> simp_all⟩

theorem causalStep : CausalStep := fun _ I σ input a b b' out out' s s' o =>
  have h : Causal.Near (I.full σ input b out) (I.full σ input b' out') I.C I.P I.D a := ⟨I.good .., I.good .., rfl, rfl, rfl, s, s', o⟩
  ⟨h.seen, fun r i x => ⟨(h.step r r (Nat.le_refl r) i x).2, h.take x⟩⟩

theorem clashStep : ClashStep := fun _ I σ input a out out' o ⟨r, i, j, e, x, y, ne, same⟩ => by
  have h : Causal.Near (I.full σ input a out) (I.full σ input a out') I.C I.P I.D a :=
    ⟨I.good .., I.good .., rfl, rfl, rfl, fun _ _ => List.prefix_rfl, fun _ _ => List.prefix_rfl, o⟩
  have l : r < (I.full σ input a out').path.length := Order.lt_of_op ((h.op x).trans e) nofun
  rw [← (h.step r r (Nat.le_refl r) i x).2, ← (h.step r r (Nat.le_refl r) j y).2] at ne same
  have hi := Order.honest (h.step r r (Nat.le_refl r) i x).1
  have hj := Order.honest (h.step r r (Nat.le_refl r) j y).1
  have e' := (h.op x).trans e
  clear h
  generalize I.full σ input a out' = F at *
  intro z
  simp only [z, Full.clash]
  cases f : List.find? _ _ with
  | some p => simpa using List.find?_some f
  | none =>
    have := List.find?_eq_none.1 f ((F.state r i).published, (F.state r j).published) (List.mem_flatMap.2 ⟨r, by simp [l, e'],
      List.mem_flatMap.2 ⟨i, by simpa using hi, List.mem_map.2 ⟨j, by simpa using hj, rfl⟩⟩⟩)
    simp [ne, same] at this

end Faest.Shamir
