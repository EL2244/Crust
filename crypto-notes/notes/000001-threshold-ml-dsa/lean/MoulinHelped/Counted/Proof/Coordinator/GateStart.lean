import MoulinHelped.Counted.Proof.Coordinator.GateLong
import MoulinHelped.Counted.Proof.Coordinator.GateLongByte
import MoulinHelped.Counted.Proof.Coordinator.GateWord
open Cost MoulinHelped.Approvals
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Cheaters.Gate
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs Function
open Cost.Data (code)
open MoulinHelped.Approvals (D Report File Grant Trace hashed holding certified ownRecord labelOf titleOf pass starting respond)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b j m n n' n'' s β π : ℕ}
  {S S' : _root_.Cost.Rep (Approvals.Hosts G)} {r : _root_.Cost.Rep X} {r' : _root_.Cost.Rep Y}

abbrev Fields := Fin 256 × Bytes × Bytes × Bytes × Option Bytes × Bytes
def fieldsOf (d : Bytes) : Option Fields := match decodeParts d with
  | some (_ :: [kind] :: _ :: roster :: _ :: name :: more) => some (kind, roster, name, if kind = 3 then more.headD [] else roster, more.getLast?,
      more.headD [])
  | _ => none
def fieldsBy (z : List Bytes × Option Bytes) : Option Fields := if 6 ≤ z.1.length ∧ (z.1.getD 1 []).length = 1 then
  some ((z.1.getD 1 []).getD 0 0, z.1.getD 3 [], z.1.getD 5 [], if (z.1.getD 1 []).getD 0 0 = 3 then z.1.getD 6 [] else z.1.getD 3 [],
    if z.1.length = 7 then z.2 else none, z.1.getD 6 []) else none
theorem fieldsOf_eq (d : Bytes) : fieldsOf d = (brief d).elim none fieldsBy := by
  unfold fieldsOf brief
  rcases decodeParts d with _ | _ | ⟨a, _ | ⟨_ | ⟨kind, _ | _⟩, _ | ⟨b, _ | ⟨roster, _ | ⟨c, _ | ⟨name, _ | ⟨y, more⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [fieldsBy, List.getLast?_cons_cons]
abbrev fieldRep (β : ℕ) : _root_.Cost.Rep Fields := _root_.Cost.both (sized 10) (_root_.Cost.both (sized β) (_root_.Cost.both (sized β) (_root_.Cost.both (sized β) (_root_.Cost.both (maybe (sized β)) (sized β)))))
theorem fields_made : Made 6000 fun g => ∀ E β (d : Bytes) w, 2 ^ 20 ≤ β → β < 2 ^ 257 → sized β d w →
    Ev E w (fieldsOf d) (maybe (fieldRep β)) g (2 ^ 25 + 19264 * β) := by
  apply Exists.intro; refine ⟨fun E β d w e e' h => ?_, ?_⟩
  · have := wd_long (B := β) (by omega)
    rw [fieldsOf_eq]
    apply Ev.le
    · apply Ev.caseOption (·.elim none fieldsBy) (evBrief (ev_id h) (by omega)) (evEmpty rfl); intro z
      have Z := ev_snd (E := E) (v := w) z.ok
      have A := Z.first
      have cell (i : ℕ) (hi : i < 256) : Ev E (pair w z.w) (z.a.1.getD i []) (sized β) _ _ :=
        have := evNumber (E := E) (v := pair w z.w) i hi
        evWide (Ev.wantCode (e := z.a.1.getD i [])) (by omega)
      have N : Ev E (pair w z.w) z.a.1.length (sized (wd 7)) _ _ := (inferInstance : Ev E _ z.a.1.length (upto 7) _ _).as fun _ => upto_sized
      have B := cell 1 (by decide)
      have K : Ev E (pair w z.w) ((z.a.1.getD 1 []).getD 0 0) (sized 10) _ _ :=
        evWide (inferInstance : Ev E _ ((z.a.1.getD 1 []).getD 0 0) (sized (wd 256)) _ _) (by rw [wd_eq]; decide)
      have S := evNumber (E := E) (v := pair w z.w) 6
      have T : Ev E (pair w z.w) (6 ≤ z.a.1.length) (sized 2) _ _ := inferInstance
      have M : Ev E (pair w z.w) (z.a.1.getD 1 []).length (sized (wd β)) _ _ := inferInstance
      exact evIte (evAnd T (evSame M (evNumber 1))) (evSome (evBoth K (evBoth (cell 3 (by decide)) (evBoth (cell 5 (by decide))
        (evBoth (evIte (evSame K ((evNumber 3).fin rfl)) (cell 6 (by decide)) (cell 3 (by decide)))
          (evBoth (evIte (evSame N (evNumber 7)) Z.second (evEmpty rfl)) (cell 6 (by decide)))))))) (evEmpty rfl)
    · simp only [show wd 7 = 4 by rw [wd_eq]; decide, show Nat.size 7 = 3 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)
variable (k : Kit G)

abbrev Begun (G : Setup) := (Party G × Bytes) × Option (Grant G) × Trace G × (Party G × Bytes × Bytes × Bool) × Approvals.Hosts G
def begins (j : Party G) (τ : Trace G) (s : Approvals.Hosts G) (g : Option (Grant G)) : Approvals.Hosts G :=
  { s with grants := g.elim s.grants s.grants.erase, spent := g.toList.map (j, ·) ++ s.spent, traces := s.traces ++ [τ] }
def begin (x : Begun G) : D G Bytes := do
  let y ← Approvals.pass (.start x.1.1 x.1.2) id
  modify fun s => begins x.1.1 x.2.2.1 s x.2.1
  pure y
def begun (β : ℕ) : _root_.Cost.Rep (Begun G) := fun x w => _root_.Cost.both (sized β) (_root_.Cost.both (maybe (such grant fun g => (grants x.2.2.2.2.grants x.2.2.2.1.1
    x.2.2.2.1.2.1 x.2.2.2.1.2.2.1 x.2.2.2.1.2.2.2).head? = some g)) (_root_.Cost.both (trace β) (_root_.Cost.both (key4 β) any))) x w ∧
  (code (ByteMove.start x.1.1 x.1.2 : ByteMove G)).size ≤ β ∧ x.2.2.1.live ∧ x.2.2.1.n = 0
variable {k} in
theorem grown_push {s : Approvals.Hosts G} {τ : Trace G} {l} (h : stands k β a j s w) (e : τ.n = 0) (q : l = s.traces ++ [τ]) :
    l.length ≤ j + 1 ∧ ∀ τ ∈ l, τ.n ≤ j + 1 := by
  subst q
  refine ⟨by have := h.2.2.1; simp; omega, fun y u => ?_⟩
  rcases List.mem_append.1 u with u | u
  exacts [(h.2.2.2 y u).trans j.le_succ, by rw [List.mem_singleton.1 u, e]; omega]
theorem begin_moves : Moves k 6000 begun (fun β j x => pin (stands k β j j) x.2.2.2.2) begin back ⟨35 * 2 ^ 11, 33, 0, 0, 1, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h.1⟩
    apply dLe
    · apply dNext (dPass 4 (y := x.1) gotCode rfl h.2.1 rfl fun _ _ => back_of); intro y
      apply dBind (stands k β (j + 1) (j + 1)) (r := any); swap
      · exact fun _ => dPure got
      apply dModify; intro z
      have Z := evPinned (E := E) (v := pair w y.w) z.ok
      have l : z.a.traces.length < 2 ^ 299 := by have := z.ok.1.2.2.1; omega
      have g := grown_push z.ok.1 h.2.2.2 rfl
      apply Ev.caseOption (begins x.1.1 x.2.2.1 z.a) (r := such grant fun g => (grants x.2.2.2.2.grants x.2.2.2.1.1
        x.2.2.2.1.2.1 x.2.2.2.1.2.2.1 x.2.2.2.1.2.2.2).head? = some g) got
      · exact evState (logsUp Z) ((push_makes k).call (evOn Z (x := x.2.2.1) got ⟨h.2.2.1, l⟩)) g
      intro u
      have U := ev_snd (E := E) (v := pair (pair w y.w) z.w) u.ok.1
      have : Has grant u.a u.w := ⟨u.ok.1⟩
      have A : Ev E (pair (pair (pair w y.w) z.w) u.w) (x.1.1, u.a) spending _ _ := (evBoth (evWide (gotCode (x := x.1.1)).party (show 257 ≤ 301 by decide))
        (evBoth (got (x := u.a.joins)) (evBoth ((got (x := u.a.r) (r := report)).as fun _ => filed_of) (got (x := u.a.new))))).as fun _ => id
      exact evState (logSpent (evLogs Z.up) A) ((push_makes k).call (evSuch (evBoth ((spend_makes k).call (evOn Z.up (x := (x.2.2.2.1, u.a))
        (evBoth got (evEmpty trivial)) (by dsimp only; rw [z.ok.2.1]; exact u.ok.2))) (got (x := x.2.2.1))) ⟨h.2.2.1, l⟩)) g
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def startOn (j : Party G) (data : Bytes) (s : Approvals.Hosts G) (t : Fields) (joins : Bool) (g : Option (Grant G)) : D G Bytes := do
  Approvals.need ((t.1 = 2 ∨ t.1 = 4) ∨ ∃ x ∈ g, x.apart)
  (if joins then g.map (·.r) else ((s.read k (k.host j) t.2.1).filter (·.1 = j)).map (·.2)).elim failure fun r =>
    let go := begin ((j, data), g, { party := j, parts := (decodeParts data).getD [], r := r, new := t.2.2.2.1, makes := t.1 = 1, joins := joins },
      (k.host j, t.2.2.1, t.2.2.2.1, joins), s)
    if t.1 ≠ 1 then r.keyHash >>= fun y => Approvals.need (r.committee = t.2.1 ∧ r.name = t.2.2.1 ∧ t.2.2.2.2.1 = some y) >>= fun _ => go else go
theorem starting_eq (j : Party G) (data : Bytes) : starting k j data = MonadState.get >>= fun s => (fieldsOf data).elim failure fun t =>
    let joins := decide (¬ (t.1 = 2 ∨ t.1 = 4) ∧ (G.committee j, t.2.2.2.1) ∈ s.committees)
    startOn k j data s t joins (if t.1 = 2 ∨ t.1 = 4 then none else (grants s.grants (k.host j) t.2.2.1 t.2.2.2.1 joins).head?) := by
  unfold starting fieldsOf startOn
  refine congrArg _ (funext fun s => ?_)
  simp only [← find_eq]
  rcases decodeParts data with _ | _ | ⟨a, _ | ⟨_ | ⟨kind, _ | _⟩, _ | ⟨b, _ | ⟨roster, _ | ⟨c, _ | ⟨name, more⟩⟩⟩⟩⟩⟩ <;> try rfl
  dsimp only [Option.elim, Option.getD]
  refine bind_congr fun _ => ?_
  generalize @ite (Option Report) (_ = true) (instDecidableEqBool _ _) _ _ = o
  cases o <;> rfl
theorem starting_moves : Moves k (2 ^ 17) (moved fun x : Party G × Bytes => (.start x.1 x.2 : ByteMove G)) (fun β j _ => stands k β j j)
    (fun x => starting k x.1 x.2) back ⟨40 * 2 ^ 29, 27776, 0, 3, 1, 0, 3, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h.1⟩
    apply dLe
    · rw [starting_eq]
      apply dGet; intro s
      apply dCases ((gotCode (x := x.2)).comp fun u p => fields_made.spec E β x.2 u L.large.1 L.large.2.2 p)
      · intro q; rw [q]; exact dFail
      intro t q; rw [q]
      have data : encode ((decodeParts x.2).getD []) = x.2 := by
        unfold fieldsOf at q
        rcases e : decodeParts x.2 with _ | l
        · rw [e] at q; cases q
        · exact Byte.decode_sound _ _ e
      have same (e : t.a.1 = 2 ∨ t.a.1 = 4) : t.a.2.2.2.1 = t.a.2.1 := by
        unfold fieldsOf at q; split at q
        · rw [← Option.some.inj q] at e ⊢; simp only at e ⊢; rw [if_neg (by rcases e with e | e <;> rw [e] <;> decide)]
        · cases q
      have sixth : ((decodeParts x.2).getD []).getD 6 [] = t.a.2.2.2.2.2 := by
        unfold fieldsOf at q; split at q
        · rename_i e; rw [← Option.some.inj q, e]; simp [List.head?_eq_getElem?]
        · cases q
      have two {v} : Ev E v (2 : Fin 256) (sized 9) _ _ := (evNumber 2).fin rfl
      have four {v} : Ev E v (4 : Fin 256) (sized 9) _ _ := (evNumber 4).fin rfl
      have one {v} : Ev E v (1 : Fin 256) (sized 9) _ _ := (evNumber 1).fin rfl
      dsimp only [Option.elim]
      apply dLet (x := k.host x.1) (evHost (h := gotCode)); intro o eo
      apply dLet (x := decide (¬ (t.a.1 = 2 ∨ t.a.1 = 4) ∧ (G.committee x.1, t.a.2.2.2.1) ∈ s.a.committees)) (evDecide (evAnd (evNot (evOr (evSame gotCode two) (evSame gotCode four)))
        ((known_makes k).call (evOn (a := j) (b := j) got (x := (G.committee x.1, t.a.2.2.2.1)) (evBoth (evHome (h := gotCode)) got))))); intro b eb
      rw [← eb]
      apply dLet (x := if t.a.1 = 2 ∨ t.a.1 = 4 then none else (grants s.a.grants (k.host x.1) t.a.2.2.1 t.a.2.2.2.1 b.a).head?)
        (evIte (evOr (evSame gotCode two) (evSame gotCode four)) (evEmpty rfl) (eo ▸ evFound (a := j) (b := j) got (h := o.a) (evBoth got (evBoth got (evBoth got got))))); intro g eg
      rw [← eg, startOn]
      apply dNeed (evOr (evOr (evSame gotCode two) (evSame gotCode four)) (Ev.test (a := 2) (Ev.caseOption (·.elim False (·.apart)) (got (x := g.a) (r := maybe grant)) (evEmpty no_zero)
        fun u => got (x := u.a.apart)) (by cases g.a <;> simp))); intro ok
      apply dCases (r' := report) (o := if b.a then g.a.map (·.r) else ((s.a.read k (k.host x.1) t.a.2.1).filter (·.1 = x.1)).map (·.2))
        (evIte (evIs gotCode) (Ev.caseOption (·.map (·.r)) (got (x := g.a) (r := maybe grant)) (evEmpty (x := none) rfl) fun u =>
          evSome (got (x := u.a.r))) (Ev.caseOption (fun e => (e.filter (·.1 = x.1)).map (·.2))
          (eo ▸ evReadAt (a := j) (b := j) got (h := o.a) gotCode got) (evEmpty (x := none) rfl) fun u =>
          (evIte (evSame (gotCode (x := u.a.1)) (gotCode (x := x.1))) (evSome (got (x := u.a.2) (r := report)))
            (evEmpty (x := none) rfl)).as fun _ p => by simpa [Option.filter, apply_ite (Option.map _)] using p))
      · intro q; rw [q]; exact dFail
      intro r q; rw [q]; dsimp only [Option.elim]
      have G1 : ∀ y, g.a = some y → (grants s.a.grants (k.host x.1) t.a.2.2.1 t.a.2.2.2.1 b.a).head? = some y := fun y e => by
        rw [eg] at e; split_ifs at e; exact e
      have go {v c m} (V : Ev E v (x, g.a, t.a, r.a, b.a, o.a) (_root_.Cost.both (sized β) (_root_.Cost.both (maybe grant) (_root_.Cost.both (fieldRep β) (_root_.Cost.both report
          (_root_.Cost.both (sized 2) seat))))) c m) (n : t.a.2.2.2.1.length ≤ 64) : Ev E v ((x, g.a,
          (⟨x.1, (decodeParts x.2).getD [], r.a, t.a.2.2.2.1, t.a.1 = 1, b.a, 0, [], true⟩ : Trace G),
          (k.host x.1, t.a.2.2.1, t.a.2.2.2.1, b.a), s.a) : Begun G)
          (begun β) _ _ :=
        have X := V.first.as (Sub.out (r' := _root_.Cost.both (sized β) (sized β)) x)
        have T := V.second.second.first
        have B := V.second.second.second.second.first
        (evBoth V.first (evBoth (V.second.first.as (r' := maybe (such grant fun g => (grants s.a.grants (k.host x.1) t.a.2.2.1
          t.a.2.2.2.1 b.a).head? = some g)) fun _ p => by
            rcases e : g.a with _ | y <;> rw [e] at p
            exacts [p, ⟨p.1, p.2, G1 y e⟩]) (evBoth ((evBoth X.first.party (evBoth X.second (evBoth V.second.second.second.first
          (evBoth (T.second.second.second.first.tight (hash_iff.2 ⟨rfl, n⟩).2) (evBoth (evDecide (evSame T.first one)) (evBoth B
          (evBoth (ev_num 0 301) (evBoth (evWide evNone (show 2 ≤ 520 by decide)) (evBoth (evAmong T.second.second.second.second.second
            (evPoint (h := X.first.party)) (L.large.2.2.trans (by decide))) (evEmpty (x := ()) trivial)))))))))).as
            (r' := trace β) fun _ p => by unfold trace Keeps; rw [data, sixth]; exact p)
          (evBoth (evBoth (eo ▸ V.second.second.second.second.second) (evBoth T.second.second.first
            (evBoth T.second.second.second.first B))) (evEmpty trivial))))).as fun _ p => ⟨p, h.2, rfl, rfl⟩
      have short (e : ¬ (t.a.1 = 2 ∨ t.a.1 = 4)) : t.a.2.2.2.1.length ≤ 64 := by
        obtain ⟨y, p, -⟩ := ok.resolve_left e
        have u := List.of_mem_filter (List.mem_of_head? (G1 y p))
        simp only [picks, decide_eq_true_eq] at u
        have := g.ok; rw [show g.a = some y from p] at this
        exact u.2.2.2 ▸ (hash_iff.1 this.2.2.2.2.1).2
      apply dIte (evNot (evSame gotCode one))
      · intro e
        apply dNext ((keyHash_does k).call (evFiled got)); intro y
        apply dNeed (evAnd (evSame (rosterOf (flat got)) gotCode) (evAnd (evSame (nameOf (flat got)) gotCode)
          (Ev.caseOption (· = some y.a) (got (x := t.a.2.2.2.2.1) (r := maybe (sized β))) (ev_false (by simp)) fun u =>
            (evSame (gotCode (x := u.a)) (gotCode (x := y.a))).test (by simp)))); intro p
        apply (begin_moves k).call hj
        · refine go (evBoth got (evBoth got (evBoth got (evBoth got (evBoth got got))))) ?_
          by_cases e : t.a.1 = 2 ∨ t.a.1 = 4
          · have : t.a.2.2.2.1 = t.a.2.1 := same e
            rw [this, ← p.1]; exact r.ok.2.1
          · exact short e
        · exact fun _ _ => id
      · intro e
        apply (begin_moves k).call hj
        · exact go (evBoth got (evBoth got (evBoth got (evBoth got (evBoth got got))))) (short (by rw [not_not.1 e]; decide))
        · exact fun _ _ => id
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Gate
