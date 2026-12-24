import Shamir.Protocol.Layout
import Shamir.Protocol.Basic
import Rep3.Protocol.Paths
/-! A member reads only its own streams, and only their first bits. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
namespace Rd
variable {n : Nat} {G : Committee n} {D : Nat}

theorem sum_congr' {m : Nat} {f g : Fin m → K} (h : ∀ i, f i = g i) : sum f = sum g := congrArg _ (funext h)
theorem eval_congr' {m ν : Nat} {c : Table m ν} {x y : Sharing m ν} (h : ∀ i p, c i p = true → x i p = y i p) : c.eval x = c.eval y :=
  sum_congr' fun i => sum_congr' fun p => by
    cases e : c i p
    · rfl
    · simp only [times, ite_true, h i p e]

theorem own_mem (i : Fin n) : StreamId.own i ∈ G.ids :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_cons_self⟩)
theorem share_mem {i j : Fin n} (h : j ≠ i) : StreamId.share i j ∈ G.ids :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp [h]⟩)⟩)
theorem pad_mem {i j : Fin n} (h : j ≠ i) : StreamId.pad i j ∈ G.ids :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp [h]⟩)⟩)
theorem group_mem (h : G.seeded = true) {Q} (hQ : Q ∈ G.quorums) : StreamId.group Q ∈ G.ids :=
  List.mem_append_right _ (by simp only [h, ite_true]; exact List.mem_map_of_mem hQ)

structure Near (G : Committee n) (D : Nat) (i : Fin n) (τ τ' : Streams n) : Prop where
  laws : G.scheme.Laws
  courts : ∀ j, G.scheme.LawsFor (G.scheme.court j)
  self : ∀ j, G.scheme.court j j = true
  eq : ∀ s ∈ G.ids, s.heldBy i = true → ∀ k, k < D → τ s k = τ' s k

def Ok (G : Committee n) (D : Nat) (op : Op n) : Prop := ∀ s F t k p, G.Reads op s F t k p → ∀ b, b < F.size → ∀ m ∈ op.supply.place s t k p b, m < D

section
variable {i : Fin n} {τ τ' : Streams n} {x : Input} {r : Nat} {op : Op n} (h : Near G D i τ τ') (o : Ok G D op)
include h o

theorem read_eq {s F t k p} (m : s ∈ G.ids) (b : s.heldBy i = true) (e : G.Reads op s F t k p) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).read s F t k p = (⟨i, r, op.supply, τ', x⟩ : Source G).read s F t k p := by
  exact gather_congr _ fun c hc a ha => h.eq _ m b _ (o _ _ _ _ _ e c hc a ha)

theorem deal_eq (F v) {t k} (e : ∀ j (p : Fin G.ν), G.scheme.court i j = false → G.Reads op (.share i j) F t k p) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).deal F v t k = (⟨i, r, op.supply, τ', x⟩ : Source G).deal F v t k := by
  funext j p
  simp only [Source.deal, Scheme.filled]
  refine congrArg (HAdd.hAdd _) (eval_congr' fun j' q e' => ?_)
  have c : ¬ G.scheme.court i j' = true := fun c => by rw [(h.courts i).fillReads j p j' q c] at e'; cases e'
  have ne : j' ≠ i := fun e' => c (e' ▸ h.self _)
  exact read_eq h o (share_mem ne) (by simp [StreamId.heldBy]) (e _ _ (by simpa using c))

theorem secret_eq {b} (hb : b < op.batches) (k) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).secret b k = (⟨i, r, op.supply, τ', x⟩ : Source G).secret b k :=
  read_eq h o (own_mem i) (by simp [StreamId.heldBy]) (.own i k hb)

theorem dealt_eq (F j) {t k} (e : ∀ p : Fin G.ν, G.scheme.court j i = false → G.Reads op (.share j i) F t k p) (m) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).dealt F j t k m = (⟨i, r, op.supply, τ', x⟩ : Source G).dealt F j t k m := by
  funext p
  simp only [Source.dealt]
  split
  · rfl
  · rename_i c
    have ne : i ≠ j := fun e' => c (e' ▸ h.self _)
    exact read_eq h o (share_mem ne) (by simp [StreamId.heldBy]) (e p (by simpa using c))

theorem zeroShare_eq (F) {t k} (e : ∀ a b, a < b → G.Reads op (.pad a b) F t k 0) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).zeroShare F t k = (⟨i, r, op.supply, τ', x⟩ : Source G).zeroShare F t k := by
  refine sum_congr' fun j => ?_
  dsimp only
  split
  · rfl
  · rename_i ne
    split
    · exact read_eq h o (pad_mem ne) (by simp [StreamId.heldBy]) (e _ _ (by omega))
    · exact read_eq h o (pad_mem (Ne.symm ne)) (by simp [StreamId.heldBy]) (e _ _ (by omega))

theorem seeded_eq (s : G.seeded = true) {t e} (ht : op.draws[t]? = some e) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).seededShare e.2 t = (⟨i, r, op.supply, τ', x⟩ : Source G).seededShare e.2 t := by
  funext p
  refine total_congr fun Q hQ => ?_
  dsimp only [Table.scale]
  cases e : setOf Q i
  · have sz : (setOf Q).size = n - G.scheme.d := by simpa using (List.mem_filter.1 hQ).2
    simp only [(h.laws.sets _ sz).oneOutside i p e, times, Bool.false_eq_true, ite_false]
  · rw [read_eq h o (group_mem s hQ) e (.group Q s ht)]

theorem pads_eq (pool) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).pads op.batches pool = (⟨i, r, op.supply, τ', x⟩ : Source G).pads op.batches pool := by
  funext r' b j k
  simp only [Source.pads]
  refine ite_congr rfl (fun c => ite_congr rfl (fun e => ?_) fun ne => ?_) fun _ => rfl
  · subst e
    rw [secret_eq h o c.2]
    refine congrArg (HAdd.hAdd _) (sum_congr' fun l => ite_congr rfl (fun _ => rfl) fun ne => ?_)
    exact read_eq h o (pad_mem ne) (by simp [StreamId.heldBy]) (.pad _ _ k c.2 (Ne.symm ne))
  · exact read_eq h o (pad_mem (Ne.symm ne)) (by simp [StreamId.heldBy]) (.pad _ _ k c.2 ne)

theorem receive_eq (pool inbox) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).receive op.batches pool inbox = (⟨i, r, op.supply, τ', x⟩ : Source G).receive op.batches pool inbox := by
  simp only [Source.receive, pads_eq h o, Pool.mk.injEq, and_true]
  funext r' b j k
  exact ite_congr rfl (fun c => dealt_eq h o _ _ (fun p x => .share _ _ k p c.2 x) _) fun _ => rfl

theorem double_eq (pool) {t e} (ht : op.draws[t]? = some e) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).double pool e.2 t = (⟨i, r, op.supply, τ', x⟩ : Source G).double pool e.2 t := by
  unfold Source.double
  exact ite_congr rfl (fun s => seeded_eq h o s ht) fun _ => rfl

theorem additive_eq (plus) {t e} (ht : op.draws[t]? = some e) :
    (⟨i, r, op.supply, τ, x⟩ : Source G).additive plus e.2 t = (⟨i, r, op.supply, τ', x⟩ : Source G).additive plus e.2 t := by
  unfold Source.additive
  exact ite_congr rfl (fun s => by rw [seeded_eq h o s ht, zeroShare_eq h o _ fun a b l => .additive a b s ht l]) fun _ => rfl

end

theorem mem_dealKeys {op : Op n} {i j key} (m : key ∈ G.dealKeys op i j) : ∃ b k p, key = .deal b k p ∧ b < op.batches := by
  unfold Committee.dealKeys at m
  split at m
  · cases m
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at m
    obtain ⟨b, hb, k, -, p, -, rfl⟩ := m
    exact ⟨b, k, p, rfl, hb⟩

theorem named_idx {ps : List Product} {m p} (e : named ps m = some p) : ps[(ps.map (·.name)).idxOf p.name]? = some p := by
  induction ps with
  | nil => cases e
  | cons q ps ih =>
    have en : p.name = m := by simpa using List.find?_some e
    simp only [named, List.find?_cons] at e
    split at e
    · cases e; simp
    · rename_i c
      have : q.name ≠ p.name := by simpa [en] using c
      simp only [List.map_cons, List.idxOf_cons, beq_false_of_ne this]
      exact ih e

theorem named_ordinary {ps : List Product} {m p} (e : named ps m = some p) (h : ¬ p.masked = true) : named (ordinary ps) m = some p := by
  induction ps with
  | nil => cases e
  | cons q ps ih =>
    simp only [named, List.find?_cons] at e
    split at e
    · rename_i c; cases e; simp [named, ordinary, h, c]
    · rename_i c
      have := ih e
      simp only [named, ordinary, List.filter_cons] at this ⊢
      split
      · simp only [List.find?_cons, c, this]
      · exact this

section
variable {i : Fin n} {τ τ' : Streams n} {x : Input} {r : Nat} {op : Op n} (h : Near G D i τ τ') (l : Local n G.ν) (o : Ok G D op)
include h o

theorem dealKey_eq {j key} (m : key ∈ G.dealKeys op i j) :
    (⟨⟨i, r, op.supply, τ, x⟩, l⟩ : Me G).content op j key = (⟨⟨i, r, op.supply, τ', x⟩, l⟩ : Me G).content op j key := by
  obtain ⟨b, k, p, rfl, hb⟩ := mem_dealKeys m
  have : (⟨i, r, op.supply, τ, x⟩ : Source G).dealing j (.deal b k p) = (⟨i, r, op.supply, τ', x⟩ : Source G).dealing j (.deal b k p) := by
    simp only [Source.dealing]; rw [secret_eq h o hb, deal_eq h o _ _ fun j p x => .share _ _ k p hb x]
  cases op <;> exact this

omit h o in
theorem secrets_eq (s s' : Source G) (e : s.i = s'.i) (j) (op : Op n) : (⟨s, l⟩ : Me G).secrets j op = (⟨s', l⟩ : Me G).secrets j op := by
  obtain ⟨_, _, _, _, _⟩ := s
  obtain ⟨_, _, _, _, _⟩ := s'
  cases e
  induction op with
  | spread op ih => exact ih
  | _ => rfl

theorem message_eq (j) : (⟨⟨i, r, op.supply, τ, x⟩, l⟩ : Me G).message op j = (⟨⟨i, r, op.supply, τ', x⟩, l⟩ : Me G).message op j := by
  refine List.map_congr_left fun key m => ?_
  cases op with
  | input bits u =>
    simp only [Committee.keys, List.mem_flatMap, List.mem_map, List.mem_filter] at m
    obtain ⟨⟨a, b⟩, ⟨hb, ow⟩, p, -, rfl⟩ := m
    have ow : G.roles.owner a b = i := (of_decide_eq_true ow).1
    simp only [Me.content, Source.dealing]; rw [deal_eq h o _ _ fun j p x => ow ▸ .input p rfl hb (ow ▸ x)]
  | draw d u => exact dealKey_eq h l o m
  | layer ps king via u =>
    rcases List.mem_append.1 m with m | m
    · exact dealKey_eq h l o m
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 m
    simp only [Me.content]
    cases e : named ps q.name with
    | none => simp only [Option.elim]
    | some p =>
      simp only [Option.elim]
      refine congrArg (fun w => if toKings ps via q.name = true then king.part p j w else w) ?_
      simp only [Me.word]
      refine congrArg (HAdd.hAdd _) (ite_congr rfl (fun mk => congrArg (HAdd.hAdd _) ?_) fun nm => ?_)
      · exact zeroShare_eq h o _ fun a b l => .zero a b (named_idx e) mk l
      · have := named_idx (named_ordinary e nm)
        simp only [Me.additiveShare, pads_eq h o]
        exact additive_eq h o _ (e := (.wire (.result p.name), p.field))
          (by simp only [Op.draws, results, Op.products, List.getElem?_map, this, Option.map_some])
  | settle ps king via => obtain ⟨q, -, rfl⟩ := List.mem_map.1 m; rfl
  | compare => simp only [Committee.keys, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> rfl
  | certify q s mono fresh => obtain ⟨q, -, rfl⟩ := List.mem_map.1 m; rfl
  | reshare q p ps s => obtain ⟨q, -, rfl⟩ := List.mem_map.1 m; rfl
  | spread op =>
    simp only [Committee.keys, List.mem_flatMap, List.mem_map] at m
    obtain ⟨g, -, p, -, rfl⟩ := m
    simp only [Me.content]
    rw [secrets_eq l ⟨i, r, (Op.spread op).supply, τ, x⟩ ⟨i, r, (Op.spread op).supply, τ', x⟩ rfl]; rfl
  | _ =>
    simp only [Committee.keys, List.mem_flatMap, List.mem_map] at m
    obtain ⟨g, -, p, -, rfl⟩ := m; rfl

theorem inbox_eq (got) : (⟨⟨i, r, op.supply, τ, x⟩, l⟩ : Me G).inbox op got = (⟨⟨i, r, op.supply, τ', x⟩, l⟩ : Me G).inbox op got := by
  funext j; simp only [Me.inbox, message_eq h l o]

theorem drawn_eq (inbox) : (⟨⟨i, r, op.supply, τ, x⟩, l⟩ : Me G).drawn op inbox = (⟨⟨i, r, op.supply, τ', x⟩, l⟩ : Me G).drawn op inbox := by
  have lt {it e} (f : op.draws.zipIdx.find? (·.1.1 = it) = some e) : op.draws[e.2]? = some e.1 :=
    List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some f)
  simp only [Me.drawn, Local.mk.injEq, and_true]
  refine ⟨receive_eq h o _ _, ?_, ?_⟩
  · funext it
    cases f : op.draws.zipIdx.find? (·.1.1 = it) with
    | none => simp only [Option.elim]
    | some e => simp only [Option.elim, Me.shamirShare, receive_eq h o]; exact double_eq h o _ (lt f)
  · funext it
    cases f : op.draws.zipIdx.find? (·.1.1 = it) with
    | none => simp only [Option.elim]
    | some e => simp only [Option.elim, Me.additiveShare, pads_eq h o]; exact additive_eq h o _ (lt f)

theorem update_eq (inbox) : (⟨⟨i, r, op.supply, τ, x⟩, l⟩ : Me G).update op inbox = (⟨⟨i, r, op.supply, τ', x⟩, l⟩ : Me G).update op inbox := by
  have d := drawn_eq (x := x) (r := r) h l o inbox
  cases op with
  | input bits u =>
    simp only [Me.update, d, Local.mk.injEq, and_true, true_and]
    funext it
    split
    · rename_i a b
      split
      · rename_i m
        exact dealt_eq h o _ _ (fun p x => .input p rfl m x) _
      · rfl
    · rfl
  | _ => simp only [Me.update, d]

end

def opens : Op n → Nat | .opening x .. => x.length | _ => 0

theorem length_record (hν : G.scheme.Laws) (me : Me G) (op inbox out) : (me.record op inbox out).opened.length = out.opened.length + opens op := by
  cases op <;> try simp [Me.record, opens]
  rw [G.length_values hν _ rfl]; rfl

theorem steps_eq {S inputs i x} {σ σ' : Streams n} (h : Near G D i σ σ') {k k'} (ops : List (Op n))
    (l : Progress n G.ν) (o : ∀ op ∈ ops, Ok G D op)
    (e : ∀ l' : Progress n G.ν, l'.output.opened.length = l.output.opened.length + (ops.map opens).sum → k l' = k' l') :
    (⟨S, inputs, i, x, σ⟩ : Member G).steps k ops l = (⟨S, inputs, i, x, σ'⟩ : Member G).steps k' ops l := by
  induction ops generalizing l with
  | nil => exact e l rfl
  | cons op ops ih =>
    have oo := o op List.mem_cons_self
    simp only [Member.steps, message_eq h _ oo, inbox_eq h _ oo, update_eq h _ oo]
    congr 1
    funext got
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    refine ih _ (fun q m => o q (List.mem_cons_of_mem _ m)) fun l' b => e l' ?_
    rw [b, length_record h.laws]; simp only [List.map_cons, List.sum_cons]; omega

theorem sum_zero {l : List (Op n)} (h : ∀ op ∈ l, opens op = 0) : (l.map opens).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a List.mem_cons_self, ih fun q m => h q (List.mem_cons_of_mem _ m)]

theorem ops_facts (S : Settings n) (inputs before i) : ((S.ops inputs before i).map opens).sum = i.opens.length := by
  have c (m a b) : ∀ op ∈ (S.certify before m a b : List (Op n)), opens op = 0 := by simp [Settings.certify, opens]
  cases i with
  | check =>
    refine sum_zero fun op m => ?_
    simp only [Settings.ops, Settings.stage, reveal, List.mem_append, List.mem_flatMap, List.mem_cons] at m
    rcases m with ⟨k, -, m | rfl | m⟩ | rfl | m
    · split at m
      · exact c _ _ _ _ m
      · split at m
        · cases m
        · exact c _ _ _ _ m
    · rfl
    · split at m
      · split at m <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        · rcases m with rfl | rfl <;> rfl
        · subst m; rfl
      · obtain rfl := List.mem_singleton.1 m; rfl
    · rfl
    · split at m <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      · rcases m with rfl | rfl <;> rfl
      · subst m; rfl
  | opening y => simp only [Settings.ops, reveal]; split <;> split <;> simp [Settings.certify, opens, Instr.opens]
  | give y => simp only [Settings.ops]; split <;> simp [Settings.certify, opens, Instr.opens]
  | _ => simp [Settings.ops, opens, Instr.opens]

theorem opsFrom_append (S : Settings n) (inputs before a b) :
    S.opsFrom inputs before (a ++ b) = S.opsFrom inputs before a ++ S.opsFrom inputs (before ++ a) b := by
  induction a generalizing before with
  | nil => simp [Settings.opsFrom]
  | cons i a ih => simp [Settings.opsFrom, ih]

theorem ok_of_fits {path : List (Op n)} (f : G.Fits D path) {op} (m : op ∈ path) : Ok G D op := by
  obtain ⟨r, l, rfl⟩ := List.getElem_of_mem m
  have := f.inRange r
  rwa [show opAt path r = path[r] by simp [opAt, l]] at this

theorem run_eq {S : Settings n} {inputs i x} {σ σ' : Streams n} (h : Near G D i σ σ')
    (L : Listing) (before) (l : Progress n G.ν) (v : ∀ rest, L.Branch rest → G.Fits D (S.path inputs (before ++ rest))) :
    (⟨S, inputs, i, x, σ⟩ : Member G).run L before l = (⟨S, inputs, i, x, σ'⟩ : Member G).run L before l := by
  induction L generalizing before l with
  | done => rfl
  | step j next ih =>
    have sp (rest) : S.path inputs (before ++ j :: rest) =
        S.path inputs before ++ (S.ops inputs before j ++ S.opsFrom inputs (before ++ [j]) rest) := by
      simp [Settings.path, opsFrom_append, Settings.opsFrom]
    have one := v _ (.step (List.replicate j.opens.length false) (by simp) (Three.Paths.follow_branch (next _) []))
    rw [sp] at one
    simp only [Member.run]
    refine steps_eq h _ l (fun op m => ok_of_fits one (by simp [m])) fun l' b => ih _ _ _ fun rest br => ?_
    rw [List.append_assoc]
    exact v _ (.step _ (by rw [List.length_drop, b, ops_facts]; omega) br)

end Rd

theorem readsStep : ReadsStep := fun n G P choice D laws valid i ident input τ τ' e => by
  have v := valid ident
  have h : Rd.Near G D i τ τ' := ⟨laws, laws.forCourt, laws.court_self, e⟩
  have fit := v.fits _ (Three.Paths.follow_branch (choice ident).listing [])
  refine Rd.steps_eq h _ _ (fun op m => ?_) fun l _ => Rd.run_eq h _ _ _ fun rest b => v.fits _ b
  obtain rfl := List.mem_singleton.1 m
  exact Rd.ok_of_fits fit List.mem_cons_self

end Faest.Shamir
