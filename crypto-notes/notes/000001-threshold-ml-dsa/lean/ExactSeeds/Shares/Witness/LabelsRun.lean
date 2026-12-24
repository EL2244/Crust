import ExactSeeds.Shares.Witness.LabelsPlay
import ExactSeeds.Proof.RulesBase
/-! # The attempt in the labels of masks: the program against the parties

This file follows the program against parties that read their streams through any function. All three holders take each ask, and
reach the round of Fetch on one view. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open Protocol (State Local MayJoin MayStart Started partsOf newOf settle)
open ExactSeeds.Proof (chalOf challenges_eq)

/-! ## The rules leave the values -/

section Rules
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q : Type} {R : Q → Type} {C : Finset G.H} {cap : ℕ} {hash : Bytes → Prog Q R Out}
  {a : Rho × Mat} {s : Pair} {H : Bytes → Out}
theorem settle_keeps (r : RunReq Γ.N) (st : State Γ.N (Held ρ)) : ∃ st', settle (Q := Q) (R := R) Γ ρ (trueValues Γ.N ρ Γ.σ a.2 s) r st = pure st' ∧
    st'.values = st.values ∧ st'.batches = st.batches ∧ st'.party = st.party := by
  unfold settle
  induction r.attempts generalizing st with
  | nil => exact ⟨st, rfl, rfl, rfl, rfl⟩
  | cons y l ih =>
    rw [List.foldlM_cons]
    split_ifs
    · exact ih { st with settled := update st.settled y (some r.msg), signed := r.msg :: st.signed }
    · exact ih st
theorem start_keeps {i r} {st : State Γ.N (Held ρ)} (n : i ∉ C) (may : MayStart Γ st i r) : ∃ st',
    memory (G := G) ρ C cap hash a s (.start i r) st = pure (.done, st') ∧ st'.values = st.values ∧
      ∀ j ≠ i, MayStart Γ st j r → MayStart Γ st' j r := by
  have keep {st' : State Γ.N (Held ρ)} {p} (b : st'.batches = st.batches) (e : st'.party = update st.party i p) (j) (ne : j ≠ i)
      (h : MayStart Γ st j r) : MayStart Γ st' j r := by
    unfold MayStart State.From at h ⊢
    rwa [b, e, update_of_ne ne]
  have two (test : Prop) [Decidable test] (st₁ : State Γ.N (Held ρ)) : ∃ st', (if test then (Protocol.Answer.done (ρ := ρ), ·) <$>
      settle (Q := Q) (R := R) Γ ρ (trueValues Γ.N ρ Γ.σ a.2 s) r st₁ else pure (.done, st₁)) = pure (.done, st') ∧
      st'.values = st₁.values ∧ st'.batches = st₁.batches ∧ st'.party = st₁.party := by
    split_ifs
    · obtain ⟨st', e, k⟩ := settle_keeps (Q := Q) (R := R) (a := a) (s := s) r st₁
      exact ⟨st', by rw [e]; rfl, k⟩
    · exact ⟨_, rfl, rfl, rfl, rfl⟩
  simp only [memory, if_pos (And.intro n may)]
  exact (two _ _).imp fun st' h => ⟨h.1, h.2.1, keep h.2.2.1 h.2.2.2⟩
theorem reply_keeps (hH : ∀ y, hash y = pure (H y)) (i n z) (st : State Γ.N (Held ρ)) : ∃ y,
    memory (G := G) ρ C cap hash a s (.reply i n z) st = pure y ∧ y.2.values = st.values := by
  simp only [memory]
  split
  · rw [challenges_eq _ _ hH, pure_bind]
    split <;> exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
theorem replies_keep (hH : ∀ y, hash y = pure (H y)) (i n) (l : List Reply) (y : Protocol.Answer ρ × State Γ.N (Held ρ)) : ∃ y',
    l.foldlM (fun y z => memory (G := G) ρ C cap hash a s (.reply i n z) y.2) y = pure y' ∧ y'.2.values = y.2.values := by
  induction l generalizing y with
  | nil => exact ⟨y, rfl, rfl⟩
  | cons z l ih =>
    obtain ⟨y₁, e, k⟩ := reply_keeps (G := G) (C := C) (cap := cap) (a := a) (s := s) hH i n z y.2
    obtain ⟨y₂, e', k'⟩ := ih y₁
    exact ⟨y₂, by rw [List.foldlM_cons, e, pure_bind, e'], k'.trans k⟩
/-- The vector `b` of each slot on the low part of batch 0 has one entry 1 at most. -/
def OneHot (h : Held ρ) : Prop := ∀ i j, ∃ o, (h.slot (0, i) .low j).b = unit o
theorem slotOf_hot {n} (σ : Sorting n) (w y j ζ o) : ∃ o', (slotOf σ w y j ζ o).b = unit o' := by
  simp only [slotOf]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
theorem go_hot (r z named h) : Leaves OneHot ((trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ a.2 s).go 0 r z named h) := by
  have any {α β : Type} {P : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) :=
    leaves_bind (leaves_all (fun _ => trivial) p) fun a _ => h a
  refine any _ fun k => any _ fun f => any _ fun g => any _ fun ω => any _ fun ζ i j => ?_
  simp only [if_true]
  exact slotOf_hot ..
end Rules

namespace Choices
variable {σ : Slots} {G : Engine (three σ)} {ρ : Rule} (x : Choices G ρ)

/-! ## The batch -/

/-- The states of the rules after the approvals and the name, a join, the acceptance of the offer and a pass. -/
def named₂ : St ρ :=
  let st : St ρ := State.start (Held.empty ρ)
  { put (put st 0 { st.party 0 with approves := [x.msg] }) 1 { st.party 1 with approves := [x.msg] } with
    batches := [⟨twoBatch, false, false, false⟩] }
def join₂ (st : St ρ) (i : Fin 3) : St ρ := put st i { st.party i with
  joined := update (st.party i).joined 0 (some true)
  hold := fun k y => if y ∈ partsOf twoBatch k ∧ y.1 ≠ 0 then .locked 0 else (st.party i).hold k y }
def go₂ (h : Held ρ) : St ρ := { join₂ (join₂ (join₂ x.named₂ 0) 1) 2 with
  batches := [⟨twoBatch, true, false, false⟩], count := 2, values := h
  owner := fun y => if y ∈ partsOf twoBatch .kept then some (0, (partsOf twoBatch .kept).idxOf y) else none }
def pass₂ (st : St ρ) (i : Fin 3) : St ρ :=
  { put st i ((st.party i).verdict 0 twoBatch true) with batches := [⟨twoBatch, true, false, true⟩] }
def ready₂ (h : Held ρ) : St ρ := pass₂ (pass₂ (pass₂ (x.go₂ h) 0) 1) 2
theorem ready_may (h : Held ρ) (i : Fin 3) : MayStart (three σ) (x.ready₂ h) i x.both := by
  refine ⟨mem_univ _, by simp [both], subset_univ _, by simp [both], by simp [both], by simp [both], by simp [both],
    by simp [both], ?_, ?_, ⟨univ, subset_rfl, ?_⟩, ?_, by simp [both]⟩
  · fin_cases i <;> simp [both, ready₂, pass₂, put, Local.verdict, twoBatch]
  · fin_cases i <;> simp [both, ready₂, pass₂, put, Local.verdict, twoBatch, partsOf, newOf]
  · simp [both, State.From, ready₂, pass₂, twoBatch]
  · fin_cases i <;> simp [both, ready₂, pass₂, go₂, join₂, named₂, put, Local.verdict]

variable {W : World} {cap : ℕ} {a : Rho × Mat} {s : Pair} {side : Parties G ρ W} (pk : Online.Key)
  (k : side.rules = memory (G := G) ρ ∅ cap (hashIn G W) a s)
include k
omit x in
theorem acts_join₂ (m : G.Mem ρ) {st : St ρ} (i : Fin 3) (b : st.batches = [⟨twoBatch, false, false, false⟩])
    (h : (st.party i).joined 0 = none) : actsOver W pk side (.inr (.plain (.join i 0))) (m, st) = pure (.plain .done, joined m, join₂ st i) := by
  simp only [actsOver, front, k, memory, Protocol.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨notMem_empty _, mem_univ _, by simp [twoBatch], h, by simp [twoBatch],
    fun k => by cases k <;> simp [partsOf, newOf, twoBatch]⟩]
  simp only [join₂, put, b]; rfl
theorem acts_go₂ (cp : 2 ≤ cap) {m : G.Mem ρ} {g} (o : m.offers g = some x.offer) :
    Leaves (fun r => ∃ h, OneHot h ∧ r = (.plain .done, { m with digest := update m.digest 0 (some g) }, x.go₂ h))
      (actsOver W pk side (.inr (.go g)) (m, join₂ (join₂ (join₂ x.named₂ 0) 1) 2)) := by
  have b : (join₂ (join₂ (join₂ x.named₂ 0) 1) 2).batches[x.offer.b]? = some ⟨twoBatch, false, false, false⟩ := rfl
  simp only [actsOver, front, k, memory, Protocol.host, o, b]
  rw [if_pos ⟨trivial, by simp [twoBatch], fun j _ n => by fin_cases j <;> simp [join₂, put, offer], cp, fun _ _ => by simp [offer]⟩,
    bind_assoc]
  exact leaves_bind (go_hot (Γ := three σ) ..) fun h hot => ⟨h, hot, rfl⟩
theorem acts_pass₂ (m : G.Mem ρ) {st : St ρ} (i : Fin 3) {p} (b : st.batches = [⟨twoBatch, true, false, p⟩])
    (h : (st.party i).joined 0 = some true) : ∃ m' : G.Mem ρ, m'.runs = m.runs ∧
    actsOver W pk side (.inr (.verdict i 0 true x.points)) (m, st) = pure (.plain .done, m', pass₂ st i) := by
  refine ⟨if ¬ m.passed 0 then { m.name (some 0) x.points with passed := update m.passed 0 True } else m, by split_ifs <;> rfl, ?_⟩
  simp only [actsOver, front, k, memory, Protocol.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨notMem_empty _, h, by simp⟩]; simp [pass₂, put]
/-- The batch passes at all three holders. -/
theorem prepare_goes (cp : 2 ≤ cap) {α : Type} {P} {f : Unit → G.Caller ρ W α}
    (next : ∀ (m : G.Mem ρ) h T, m.runs = (fun _ => []) → OneHot h → Goes (actsOver W pk side) (keeps G.uniform) P (f ()) (m, x.ready₂ h) T) (T) :
    Goes (actsOver W pk side) (keeps G.uniform) P (x.prepare W >>= f) (Mem.start G ρ, State.start (Held.empty ρ)) T := by
  simp only [prepare, asks, bind_assoc, pure_bind]
  refine .plain (y := .plain .done) (s' := (x.fixed, State.start (Held.empty ρ))) (by simp only [actsOver, front]; exact if_pos rfl) ?_
  refine .plain (by simp only [actsOver, front, k]; rfl) (.plain (by simp only [actsOver, front, k]; rfl) ?_)
  refine .plain (y := .plain .done) (s' := ({ x.fixed with reqs := [twoBatch] }, x.named₂)) (by simp only [actsOver, front, k]; rfl) ?_
  refine .plain (acts_join₂ pk k _ 0 rfl rfl) (.plain (acts_join₂ pk k _ 1 rfl rfl) (.plain (acts_join₂ pk k _ 2 rfl rfl) ?_))
  generalize hm : joined (joined (joined { x.fixed with reqs := [twoBatch] })) = m
  have known : m.known ≠ none := hm ▸ nofun
  have runs : m.runs = fun _ => [] := hm ▸ rfl
  refine .step (leaves_served (P := fun r => ∃ g, r = (.digest g, m.offer g x.offer, join₂ (join₂ (join₂ x.named₂ 0) 1) 2)) ?_ _ _) ?_
  · simp only [actsOver, front, if_neg known]
    exact fun g => ⟨g, rfl⟩
  rintro ⟨_, T⟩ ⟨g, rfl⟩
  refine .step (leaves_served (x.acts_go₂ pk k cp (by simp only [Mem.offer, update_self])) _ _) ?_
  rintro ⟨_, T⟩ ⟨h, hot, rfl⟩
  obtain ⟨m₀, r₀, e₀⟩ := x.acts_pass₂ pk k { m.offer g x.offer with digest := update m.digest 0 (some g) } (st := x.go₂ h) 0 rfl
    (by simp [go₂, join₂, put])
  obtain ⟨m₁, r₁, e₁⟩ := x.acts_pass₂ pk k m₀ (st := pass₂ (x.go₂ h) 0) 1 rfl (by simp [pass₂, go₂, join₂, put])
  obtain ⟨m₂, r₂, e₂⟩ := x.acts_pass₂ pk k m₁ (st := pass₂ (pass₂ (x.go₂ h) 0) 1) 2 rfl (by simp [pass₂, go₂, join₂, put])
  exact .plain e₀ (.plain e₁ (.plain e₂ (next _ h T (r₂.trans (r₁.trans (r₀.trans runs))) hot)))
end Choices

/-! ## The run -/

namespace Choices
variable {σ : Slots} {G : Engine (three σ)} {ρ : Rule} (x : Choices G ρ) (f : G.Streams → G.Streams) (H : Bytes → Out) (E : Rho → Mat)
  (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The order of acts over parties that read their streams through `f`, with no corrupt holder. -/
abbrev actsReading := actsOver (.plain H E) (a, image a.2 s) (reading f ρ ∅ cap (hashIn G (.plain H E)) a s hid)
variable {f H E cap a s hid} {m : G.Mem ρ} {runs : G.H → List (Option (Bool × G.Sight))} {st : St ρ} {i : Fin 3}
/-- A start calls the oracle on the name of the run, and opens a run on the first view. -/
theorem over_start (l : 2 ≤ G.most) (may : MayStart (three σ) st i x.both) (new : runs i = []) (T) :
    Leaves (fun r => ∃ g o st', r.2 (.name (m.naming x.both)) = some g ∧ (∀ v, T (.name (m.naming x.both)) = some v → g = v) ∧
      r.1 = (o, { m with runs := update runs i [some (true, m.first x.both g)] }, st') ∧ st'.values = st.values ∧
      ∀ j ≠ i, MayStart (three σ) st j x.both → MayStart (three σ) st' j x.both)
    ((actsReading f H E cap a s hid (.inr (.start i x.both)) ({ m with runs := runs }, st)).serve (keeps G.uniform) T) := by
  obtain ⟨st', e, k⟩ := start_keeps (G := G) (cap := cap) (hash := hashIn G (.plain H E)) (a := a) (s := s) (notMem_empty i) may
  have goes (g) : (m.first x.both g).Goes (image a.2 s) := ⟨nofun, nofun⟩
  have first (g) : Mem.first { m with runs := runs } x.both g = m.first x.both g := rfl
  simp only [actsReading, actsOver, front, reading, e]
  rw [if_pos ⟨l, le_trans (by simp [both]) l, by simp [both]⟩]
  simp only [pure_bind, Bool.false_eq_true, false_and, if_false, serve_seq, serve_call, keeps, speaks, first, if_pos (goes _), Mem.put,
    new, update_self, update_idem, List.nil_append, List.length_nil, List.set_cons_zero, map_pure, serve_pure]
  split
  · rename_i v e
    exact ⟨v, _, st', e, fun _ e' => Option.some.inj (e.symm.trans e'), rfl, k⟩
  · rename_i e
    exact fun v => ⟨v, _, st', (update_self (Hash.name (m.naming x.both)) (some v) T :), fun _ e' => (nomatch e.symm.trans e'), rfl, k⟩
/-- A reply to Top calls the oracle on the chain, and the party sends the round after Top. -/
theorem over_reply {u : G.Sight} (run : (runs i)[0]? = some (some (true, u))) (v : u.view = []) (e T) :
    let t := image a.2 s
    let z : G.Hash := .chain (u.round + 1) u.g (u.keep t e)
    Leaves (fun r => ∃ y runs' st', r.2 z = some y ∧ (∀ v, T z = some v → y = v) ∧
      r.1 = (.sent (speech a.2 t ⟨Wire.value a.2 s st.values, m.named⟩ (f (hid.mix ∅ m.streams))
        (u.next t (u.keep t e) (chalOf (three σ) H (a, t) u.req (some (u.said t (u.keep t e)))) y) i), { m with runs := runs' }, st') ∧
      st'.values = st.values ∧ ∀ j ≠ i, runs' j = runs j)
    ((actsReading f H E cap a s hid (.inr (.reply i 0 e none)) ({ m with runs := runs }, st)).serve (keeps G.uniform) T) := by
  intro t z
  have go (ch y) : (u.next t (u.keep t e) ch y).step t ≠ .stop := by
    obtain ⟨-, ⟨w, -, view⟩, -⟩ := next_top (t := t) v (u.keep t e) ch y
    rw [Sight.step, view]; nofun
  have coin (y) : ¬ u.Stops t y := by
    rintro ⟨c, n, -⟩
    exact n (by simp only [Sight.level, Sight.clock, (next_top (t := t) v 0 (fun _ => ([], 0)) (Classical.arbitrary _)).1, Option.bind_none])
  obtain ⟨l, fold, k⟩ := replies_keep (G := G) (C := ∅) (cap := cap) (hash := hashIn G (.plain H E)) (a := a) (s := s) (H := H)
    (fun _ => rfl) i 0 (u.replies t (u.keep t e) (chalOf (three σ) H (a, t) u.req (some (u.said t (u.keep t e))))) (.done, st)
  rw [actsReading, actsOver, front_top _ _ _ _ _ _ _ _ run v, takes, challenges_eq (hash := hashIn G (.plain H E)) (H := H) (hH := fun _ => rfl), v]
  simp only [t] at go coin fold
  simp only [if_neg (coin _), if_neg (go _ _), pure_bind, List.nil_append, List.head?_cons, reading, fold, speaks, map_pure, serve_seq,
    serve_call, serve_pure, keeps]
  have rest (y) (j) (n : j ≠ i) : (Mem.put { m with runs := runs } i 0 y).runs j = runs j := update_of_ne n ..
  split
  · rename_i y e
    exact ⟨y, _, l.2, e, fun _ e' => Option.some.inj (e.symm.trans e'), by rw [← k]; rfl, k, rest _⟩
  · rename_i e
    exact fun y => ⟨y, _, l.2, (update_self z (some y) T :), fun _ e' => (nomatch e.symm.trans e'), by rw [← k]; rfl, k, rest _⟩

/-- A view in the round of Fetch, on the two attempts of the batch. -/
structure AtFetch (v : G.Sight) : Prop where
  view : ∃ w, v.view = [.tops w]
  sub : v.sub = 0
  req : v.req = x.both
  batch : (v.seen 0).tag.1 = (v.seen 1).tag.1
  seen : ∀ b < 2, (v.seen b).name = (0, b) ∧ ∃ o, (v.seen b).c = sampleInBall o
variable (f H E a s hid) in
/-- **The run reaches Fetch.** Whatever the streams, the draws and the oracle give, all three holders send Fetch on one view, and the
program gives the differences of the sums of their messages. -/
theorem twin_runs (l : 2 ≤ G.most) (cp : 2 ≤ cap) :
    Leaves (fun y => ∃ named known v, x.AtFetch v ∧ OneHot y.2.2.values ∧ y.1 = some (gap (∑ j,
        (speech a.2 (image a.2 s) ⟨Wire.value a.2 s y.2.2.values, named⟩ (f (hid.mix ∅ known)) v j).1)))
      (endsOver (.plain H E) (a, image a.2 s) (reading f ρ ∅ cap (hashIn G (.plain H E)) a s hid) (x.twin (.plain H E))) := by
  refine leaves_bind (k := fun r => pure r.1) (?_ : Goes _ _ _ _ _ _) fun _ h => h
  simp only [twin, upToLast, bind_assoc, pure_bind]
  refine x.prepare_goes _ rfl cp (fun m h T new hot => ?_) _
  refine .step (x.over_start (m := m) (runs := m.runs) l (x.ready_may h 0) (congrFun new 0) T) ?_
  rintro ⟨_, T₀⟩ ⟨g, o₀, s₀, e₀, -, rfl, v₀, may₀⟩
  refine .step (x.over_start l (may₀ 1 (by simp) (x.ready_may h 1)) (by simp [new]) T₀) ?_
  rintro ⟨_, T₁⟩ ⟨_, o₁, s₁, e₁, same, rfl, v₁, may₁⟩
  obtain rfl := (same _ e₀).symm
  refine .step (x.over_start l (may₁ 2 (by simp) (may₀ 2 (by simp) (x.ready_may h 2))) (by simp [new]) T₁) ?_
  rintro ⟨_, T₂⟩ ⟨_, o₂, s₂, -, same, rfl, v₂, -⟩
  obtain rfl := (same _ e₁).symm
  dsimp only
  generalize (total o₀ o₁ o₂).getD 0 = e
  refine .step (over_reply (u := m.first x.both g) (by simp) rfl e T₂) ?_
  rintro ⟨_, T₃⟩ ⟨y, r₃, s₃, e₃, -, rfl, v₃, k₃⟩
  refine .step (over_reply (u := m.first x.both g) (by simp [k₃]) rfl e T₃) ?_
  rintro ⟨_, T₄⟩ ⟨_, r₄, s₄, e₄, same, rfl, v₄, k₄⟩
  obtain rfl := (same _ e₃).symm
  refine .step (over_reply (u := m.first x.both g) (by simp [k₃, k₄]) rfl e T₄) ?_
  rintro ⟨_, T₅⟩ ⟨_, r₅, s₅, -, same, rfl, v₅, -⟩
  obtain rfl := (same _ e₄).symm
  obtain ⟨-, ⟨w, said, view⟩, sub⟩ := next_top (t := image a.2 s) (u := m.first x.both g) rfl ((m.first x.both g).keep (image a.2 s) e)
    (chalOf (three σ) H (a, image a.2 s) x.both (some ((m.first x.both g).said (image a.2 s) ((m.first x.both g).keep (image a.2 s) e)))) y
  refine ⟨m.named, m.streams, _, ⟨⟨w, view⟩, sub, rfl, rfl, fun b lt => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · interval_cases b <;> rfl
  · change ∃ o, (chalOf (three σ) H _ x.both (some _) b).2 = _
    simp only [said, chalOf, if_pos (show b < x.both.attempts.length from lt)]
    exact ⟨_, rfl⟩
  · change OneHot s₅.values
    rwa [v₅, v₄, v₃, v₂, v₁, v₀]
  · simp only [total, Option.map_some, v₅, v₄, v₃]
    rw [Fin.sum_univ_three]; rfl
end Choices
end ExactSeeds.Shares.Witness
