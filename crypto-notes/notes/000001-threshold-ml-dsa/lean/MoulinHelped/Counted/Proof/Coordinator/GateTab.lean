import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Counted.Cheaters
import MoulinHelped.Counted.Proof.Programs.ByteStub
import MoulinHelped.Counted.Proof.Programs.SeatSet
import MoulinHelped.Proof.Packed.Base
open Cost MoulinHelped.Approvals
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Gate
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Approvals (Report Grant Trace)
variable {G : Setup} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ}

theorem evRead {_ : Data X} {f : X → Y} {x : X} {r : _root_.Cost.Rep Y} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := have : Source v f := ⟨⟩; inferInstance
theorem evPut {_ : Data X} [Inj X] {d : DecidableEq X} {f : X → Y} {x : X} {y : Y} {r : _root_.Cost.Rep Y} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m')
    (h'' : Ev E v y r c'' m'') : Ev E v (@Function.update X (fun _ => Y) d f x y) (table r) (ap .put c (.pair c' c''))
      (m + (m' + m'' + 1) + 1 + 2 * b + 1) := by
  obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  infer_instance
theorem evBoth {x : X} {y : Y} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') : Ev E v (x, y) (_root_.Cost.both r r') (.pair c c') (m + m' + 1) :=
  inferInstance
theorem evEmpty {x : X} {r : _root_.Cost.Rep X} (h : r x (num 0)) : Ev E v x r (.num 0) 1 := ⟨_, _, rfl, h, le_rfl⟩
theorem table_zero {_ : Data X} {f : X → Y} {r : _root_.Cost.Rep Y} (h : ∀ x, r (f x) (num 0)) : table r f (num 0) := fun x => by rw [get_zero]; exact h x
def such (r : _root_.Cost.Rep X) (P : X → Prop) : _root_.Cost.Rep X := fun x w => r x w ∧ P x

theorem vec_size (T : Vec 6 Fq) : (code T).size ≤ 1536 * 25 + 1 :=
  (list_size (l := List.ofFn T) (b := 24) fun x _ => (Small.out x).trans (by rw [wd_eq]; decide)).trans (by rw [List.length_ofFn])
section
variable {r : Report} [h : Ev E v r (sized b) c m]
instance : Ev E v r.committee (sized b) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1 ▸ ⟨rfl, (le_pair (u.1 ▸ u.2)).1⟩
instance evNameAt : Ev E v r.name (sized b) (.comp (placeCode 1) c) (m + 4) :=
  h.place 1 fun _ u => u.1 ▸ ⟨rfl, (le_pair (le_pair (u.1 ▸ u.2)).2).1⟩
instance : Ev E v r.rho (sized 258) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.1 ▸ ⟨rfl, Small.out (α := Fin 32 → Fin 256) _⟩
instance : Ev E v r.t (sized (2 ^ 16)) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.1 ▸ ⟨rfl, (vec_size _).trans (by decide)⟩
instance : Ev E v r.origin (sized b) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 8) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1 ▸ ⟨rfl, (le_pair (le_pair (le_pair (le_pair (u.1 ▸ u.2)).2).2).2).2⟩, le_rfl⟩
end
abbrev hash : _root_.Cost.Rep Bytes := sized 520
theorem hash_iff {y : Bytes} : hash y w ↔ w = code y ∧ y.length ≤ 64 := sized_pack.trans (and_congr Iff.rfl (by omega))
def Slim (r : Report) : Prop := r.committee.length ≤ 64 ∧ r.name.length ≤ 64 ∧ r.origin.length ≤ 64
def report : _root_.Cost.Rep Report := fun r w => w = code r ∧ Slim r
theorem report_size {r : Report} (h : report r w) : sized (2 ^ 16) r w := by
  obtain ⟨rfl, h1, h2, h3⟩ := h
  have := (hash_iff.2 ⟨rfl, h1⟩).2; have := (hash_iff.2 ⟨rfl, h2⟩).2; have := (hash_iff.2 ⟨rfl, h3⟩).2
  have := Small.out (α := Fin 32 → Fin 256) r.rho
  have := vec_size r.t
  refine ⟨rfl, ?_⟩
  change (code r.committee).size + ((code r.name).size + ((code r.rho).size + ((code r.t).size + (code r.origin).size + 1) + 1) + 1) + 1 ≤ _
  omega
theorem evReport {r : Report} (s : Slim r) (h : Ev E v r (sized b) c m) : Ev E v r report c m := h.as fun _ u => ⟨u.1, s⟩
theorem evNew {x y z : Bytes} {rho T} (h : Ev E v (x, y, rho, T, z) (sized b) c m) : Ev E v (⟨x, y, rho, T, z⟩ : Report) (sized b) c m :=
  h.as fun _ => id
theorem slim_of_reads {r : Report} (h : r.Reads) : Slim r := ⟨h.1.le, h.2.1.le, h.2.2.elim (fun e => by simp [e]) Eq.le⟩
theorem evName {r : Report} (h : Ev E v r report c m) : Ev E v r.name hash (.comp (placeCode 1) c) (m + 4) :=
  (evNameAt (h := h.as fun _ => report_size)).tight (let ⟨_, _, _, u, _⟩ := h.out; (hash_iff.2 ⟨rfl, u.2.2.1⟩).2)

def grant : _root_.Cost.Rep (Grant G) := fun g =>
  _root_.Cost.both seat (_root_.Cost.both (sized 2) (_root_.Cost.both report (_root_.Cost.both hash (sized 2)))) (g.host, g.joins, g.r, g.new, g.apart)
section
variable {g : Grant G} [h : Ev E v g grant c m]
instance : Ev E v g.host seat (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
instance : Ev E v g.joins (sized 2) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.1
instance : Ev E v g.r report (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.1
instance : Ev E v g.new hash (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.2.2.2.1
end
def laid (l : List (Grant G × ℕ)) : List (Grant G) := l.flatMap fun x => .replicate (x.2 + 1) x.1
def pile (β : ℕ) : _root_.Cost.Rep (List (Grant G)) := fun L w => ∃ l, L = laid l ∧ many (_root_.Cost.both grant (sized β)) l.length l w
theorem pile_nil : pile β ([] : List (Grant G)) (num 0) := ⟨[], rfl, many_nil.2 rfl⟩
theorem pile_cases {L : List (Grant G)} (h : pile β L w) : L = [] ∧ w = num 0 ∨
    ∃ g n l u t, L = g :: (.replicate n g ++ l) ∧ w = pair u t ∧ grant g u.fst ∧ sized β n u.snd ∧ pile β l t := by
  obtain ⟨_ | ⟨x, l⟩, rfl, h⟩ := h
  · exact .inl ⟨rfl, many_nil.1 h⟩
  · obtain ⟨u, t, rfl, h1, h2⟩ := h.split
    exact .inr ⟨x.1, x.2, _, u, t, rfl, rfl, h1.1, h1.2, l, rfl, h2.le le_rfl⟩
theorem pile_cons {L : List (Grant G)} {g n u t} (h : pile β L w) (hg : grant g u) (hn : sized β n t) :
    pile β (.replicate (n + 1) g ++ L) (pair (pair u t) w) :=
  let ⟨l, e, h⟩ := h; ⟨(g, n) :: l, by rw [e]; rfl, many.cons (r := _root_.Cost.both grant (sized β)) ⟨hg, hn⟩ h⟩
theorem evTop {L : List (Grant G)} (h : Ev E v L (pile β) c m) :
    Ev E v L.head? (maybe grant) (.comp (.ite .id (.pair (.num 1) (.comp .fst .fst)) (.num 0)) c) (m + 8 + 1) := h.comp fun _ p => by
  rcases pile_cases p with ⟨rfl, rfl⟩ | ⟨g, n, l, u, t, rfl, rfl, h1, -⟩
  exacts [⟨_, _, run_else rfl rfl, rfl, by decide⟩, ⟨_, _, run_then rfl (by simp) rfl, ⟨rfl, h1⟩, by decide⟩]
abbrev pushCode : Code := .ite (.comp .snd .fst) (.pair (.pair (.comp .fst .fst) (ap .sub (.comp .snd .fst) (.num 1))) .snd) .snd
theorem push_ev {L : List (Grant G)} {g : Grant G} {u t : Val} (h : pile β L w) (hg : grant g u) (hn : sized β n t) :
    Ev E (pair (pair u t) w) (.replicate n g ++ L) (pile β) pushCode (β + 20) := by
  have N : Ev E (pair (pair u t) w) n (sized β) (.comp .snd .fst) 3 := ⟨_, _, rfl, hn, le_rfl⟩
  have U : Ev E (pair (pair u t) w) g grant (.comp .fst .fst) 3 := ⟨_, _, rfl, hg, le_rfl⟩
  have M : Ev E (pair (pair u t) w) (n - 1) (sized β) (ap .sub (.comp .snd .fst) (.num 1)) _ := inferInstance
  refine (N.branch (p := n ≠ 0) (fun _ q => by rw [q.1]; simp [code]) (fun e => (((U.two M).two (ev_snd h)).as ?_))
    fun e => (ev_snd h).as fun _ q => by rwa [not_not.1 e]).le (by omega)
  rintro _ ⟨_, _, rfl, ⟨_, _, rfl, q1, q2⟩, q3⟩
  have := pile_cons q3 q1 q2
  rwa [Nat.sub_add_cancel (by omega)] at this
theorem evPush {L : List (Grant G)} {g : Grant G} (h : Ev E v g grant c m) (h' : Ev E v n (sized β) c' m') (h'' : Ev E v L (pile β) c'' m'') :
    Ev E v (.replicate n g ++ L) (pile β) (.comp pushCode (.pair (.pair c c') c'')) (m + m' + 1 + m'' + 1 + (β + 20) + 1) :=
  ((h.two h').two h'').comp fun _ ⟨_, _, e, ⟨_, _, e', q1, q2⟩, q3⟩ => e ▸ e' ▸ push_ev q3 q1 q2
theorem evPop {L : List (Grant G)} (h : Ev E v L (pile β) c m) :
    Ev E v L.tail (pile β) (.comp (.ite .id (.comp pushCode (.pair (.pair (.comp .fst .fst) (.comp .snd .fst)) .snd)) (.num 0)) c)
      (m + (β + 40) + 1) := h.comp fun _ p => by
  rcases pile_cases p with ⟨rfl, rfl⟩ | ⟨g, n, l, u, t, rfl, rfl, h1, h2, h3⟩
  · exact ⟨_, _, run_else rfl rfl, pile_nil, by simp⟩
  · have A : Ev E (pair u t) () (fun _ x => x = pair (pair u.fst u.snd) t) (.pair (.pair (.comp .fst .fst) (.comp .snd .fst)) .snd) 9 :=
      ⟨_, _, rfl, rfl, le_rfl⟩
    exact (Ev.branch (p := True) (t := ()) (rt := fun _ x => x = pair u t) ⟨_, 1, rfl, rfl, le_rfl⟩ (fun _ q => by simp [q])
      (fun _ => A.comp fun _ q => q ▸ push_ev h3 h1 h2) (m'' := 0) fun e => (e trivial).elim).le (by omega)
def picks (h : Party G) (name new : Bytes) (joins : Bool) (g : Grant G) : Bool :=
  g.host = h ∧ g.joins = joins ∧ g.r.name = name ∧ g.new = new
def grants (L : List (Grant G)) (h : Party G) (name new : Bytes) (joins : Bool) : List (Grant G) := L.filter (picks h name new joins)
def okays (L : List (Party G × Bytes × Bytes)) (h : Party G) (p : Prop) (m name : Bytes) : Prop := (p ↔ m.take 1 = [255]) ∧ (h, name, m) ∈ L

def Keeps (τ : Trace G) : Prop := .ofNat 256 (G.point τ.party) ∈ (τ.parts.getD 6 []).tail
def trace (β : ℕ) : _root_.Cost.Rep (Trace G) := fun τ => _root_.Cost.both seat (_root_.Cost.both (sized β) (_root_.Cost.both report (_root_.Cost.both hash (_root_.Cost.both (sized 2) (_root_.Cost.both (sized 2)
  (_root_.Cost.both cnt (_root_.Cost.both hash (_root_.Cost.both (sized 2) any)))))))) (τ.party, encode τ.parts, τ.r, τ.new, τ.makes, τ.joins, τ.n, τ.digest, Keeps τ, ())
section
variable {τ : Trace G} [h : Ev E v τ (trace β) c m]
instance : Ev E v τ.party seat (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
end
def lively (β : ℕ) : _root_.Cost.Rep (Trace G) := fun τ => _root_.Cost.both (trace β) (sized 2) (τ, τ.live)

variable (k : Kit G)
def Lives (L : List (Trace G)) (off : ℕ → Bool) (cut : Party G → ℕ) : Prop :=
  (∀ c τ, L[c]? = some τ → (τ.live ↔ ¬ off c ∧ cut (k.host τ.party) ≤ c)) ∧ (∀ c, L.length ≤ c → off c = false) ∧ ∀ h, cut h ≤ L.length
abbrev Tabs (G : Setup) := (Party G → Bytes → Bytes → Bool → List (Grant G)) × (Party G → Prop → Bytes → Bytes → Prop) ×
  (Party G × Bytes → Option (Party G × Report)) × List (ℕ × Bytes) × ℕ × (ℕ → Option (Trace G)) × (ℕ → Bool) × (Party G → ℕ)
def tabParts (s : Approvals.Hosts G) (off : ℕ → Bool) (cut : Party G → ℕ) : Tabs G :=
  (grants s.grants, okays s.approved, fun x => s.read k x.1 x.2, s.committees, s.traces.length, fun i => s.traces[i]?, off, cut)
abbrev tabRep (β : ℕ) : _root_.Cost.Rep (Tabs G) := _root_.Cost.both (table (table (table (table (pile β))))) (_root_.Cost.both (table (table (table (table (sized 2)))))
  (_root_.Cost.both (table (maybe (_root_.Cost.both seat report))) (_root_.Cost.both asSet (_root_.Cost.both cnt (_root_.Cost.both (table (maybe (trace β))) (_root_.Cost.both (table (sized 2)) (table cnt)))))))
def tabs (β : ℕ) : _root_.Cost.Rep (Approvals.Hosts G) := fun s w => ∃ off cut, tabRep β (tabParts k s off cut) w ∧ Lives k s.traces off cut
end MoulinHelped.Counted.Cheaters.Gate
