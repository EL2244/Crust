import ExactSeeds.Robust.Proof.Join.UsableFade
import ExactSeeds.Robust.Proof.Fronts
/-! # How an ask on items, runs and audits moves one party -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open Engine (front closes speaks takes auditing)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
open Robust.Proof (startAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st : J.State} {i : G.H} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ}
  {books : List J.Book} {p p' : Local Γ} {T : Bool → List (Option G.Sight)} {L : List (Refusal Γ × G.Dg × G.Seen)}

/-- The refusal comes from a run of the party, and `z` has its layout and slot under layouts that the party admits. -/
def Placed (books : List J.Book) (p : Local Γ) (y : Refusal Γ) (z : G.Seen) : Prop :=
  (∃ x ∈ p.runs, x.req = y.req) ∧ y.a < y.req.attempts.length ∧
    ∃ l, Admits books y.req l ∧ z.lay = l.getD y.a (Classical.arbitrary _) ∧ z.slot = y.req.slot y.a
/-- The view fits the place `n` in the list of runs or audits. -/
def Fitted (books : List J.Book) (p : Local Γ) (au : Bool) (n : ℕ) (u : G.Sight) : Prop :=
  u.au = au ∧ (∀ r l, u.task = .run r l → (∃ x ∈ p.runs[n]?, x.req = r) ∧ Admits books r l ∧
    ∀ a, (u.seen a).lay = l.getD a (Classical.arbitrary _) ∧ (u.seen a).slot = r.slot a) ∧
  ∀ ys, u.task = .audit ys → ∀ (a : ℕ) y, ys[a]? = some y → Placed books p y (u.seen a)
/-- Open views and refusals belong to runs of the party, and runs have layouts that it admits. -/
structure Tied (books : List J.Book) (p : Local Γ) (T : Bool → List (Option G.Sight)) (L : List (Refusal Γ × G.Dg × G.Seen)) : Prop where
  length : (T false).length = p.runs.length
  tasks : ∀ au (n : ℕ) u, (T au)[n]? = some (some u) → Fitted books p au n u
  ended : ∀ y ∈ L, Placed books p y.1 y.2.2
  planned : ∀ u ∈ p.runs, ∃ l, Admits books u.req l
theorem Placed.keeps {y z} (h : Placed (G := G) books p y z) (k : KeepsRuns p p') : Placed books p' y z :=
  let ⟨⟨x, hx, e⟩, r⟩ := h
  let ⟨x', hx', e', _⟩ := k x hx
  ⟨⟨x', hx', e'.trans e⟩, r⟩
theorem Fitted.keeps {au n u} (h : Fitted (G := G) books p au n u) (k : KeepsRuns p p')
    (f : ∀ x, p.runs[n]? = some x → ∃ x', p'.runs[n]? = some x' ∧ x'.req = x.req) : Fitted books p' au n u :=
  ⟨h.1, fun r l e =>
    let ⟨⟨x, hx, q⟩, z⟩ := h.2.1 r l e
    let ⟨x', hx', q'⟩ := f x hx
    ⟨⟨x', hx', q'.trans q⟩, z⟩, fun ys e b y k' => (h.2.2 ys e b y k').keeps k⟩
theorem Fitted.fades {au n u} (h : Fitted (G := G) books p au n u) (f : Fades E p p') : Fitted books p' au n u :=
  h.keeps f.keeps fun _ hx => let ⟨x', e, q, _⟩ := f.forward hx; ⟨x', e, q⟩
theorem Fitted.next {au n} {u : G.Sight} (h : Fitted books p au n u) (t e ch y) : Fitted books p au n (u.next t e ch y) := h
theorem Tied.fades (t : Tied books p T L) (f : Fades E p p') : Tied books p' T L :=
  ⟨t.length.trans f.length.symm, fun au n u e => (t.tasks au n u e).fades f, fun y hy => (t.ended y hy).keeps f.keeps,
    fun _ hu => let ⟨w, hw, e⟩ := f.back hu; e ▸ t.planned w hw⟩
theorem Tied.put {m : G.Mem noRule} (t : Tied books p (m.tasks · i) L) {au n o} (h : ∀ u ∈ o, Fitted books p au n u) :
    Tied books p ((m.put au i n o).tasks · i) L := by
  have e (b) : (m.put au i n o).tasks b i = if b = au then (m.tasks b i).set n o else m.tasks b i := by
    by_cases c : b = au
    · subst c; simp [Engine.Mem.put]
    · simp [Engine.Mem.put, c]
  refine ⟨?_, fun b k u q => ?_, t.ended, t.planned⟩
  · rw [e, ← t.length]; split_ifs <;> simp
  · rw [e] at q
    split_ifs at q with c
    · rw [List.getElem?_set] at q
      split_ifs at q with d d'
      · subst c d; exact h u (Option.some.inj q)
      · exact t.tasks b k u q
    · exact t.tasks b k u q
theorem Tied.shut {m : G.Mem noRule} (t : Tied books p (m.tasks · i) L) (au n) : Tied books p ((m.put au i n none).tasks · i) L :=
  t.put fun _ h => nomatch h
theorem tasks_snoc {α : Type} {l : List (Option α)} {n : ℕ} {u} (h : (l ++ [none])[n]? = some (some u)) : l[n]? = some (some u) := by
  rcases lt_or_ge n l.length with d | d
  · rwa [List.getElem?_append_left d] at h
  · rw [List.getElem?_append_right d] at h
    simpa using List.mem_of_getElem? h
theorem add_tasks {m : G.Mem noRule} {au b} {n : ℕ} {u} (h : ((m.add au i).tasks b i)[n]? = some (some u)) : (m.tasks b i)[n]? = some (some u) := by
  by_cases c : b = au
  · subst c; exact tasks_snoc (by simpa [Engine.Mem.add] using h)
  · simpa [Engine.Mem.add, c] using h

/-- The party starts the run `r`. -/
def Opens (i : G.H) (reqs : List (BatchReq Γ.N)) (p p' : Local Γ) : Prop :=
  ∃ r, i ∉ G.corrupt ∧ MayStart (alone reqs p) i r ∧ (∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16) ∧ p' = startAt p r
/-- The asks that a party takes by the order of acts of runs. -/
def Acting (i : G.H) : G.Ask noRule → Prop
  | .plain (.approve j _) | .plain (.closeRun j _) | .plain (.closeAttempt j _) | .plain (.drop j ..) | .plain (.restart j)
  | .start j .. | .audit j _ | .reply j .. => j = i
  | _ => False

theorem acts_ite {Q α : Type} {R : Q → Type} {P : α → Prop} {c : Prop} {d : Decidable c} {f g : Prog Q R α} (hf : c → Leaves P f)
    (hg : ¬ c → Leaves P g) : Leaves P (@ite _ c d f g) := by
  split_ifs with h
  exacts [hf h, hg h]

section Front
variable {m : G.Mem noRule} {n : ℕ} {x : Local Γ × G.tallies.State} {K : Prop}
variable (books i) in
/-- After the act the memory meets `P`, and the notes are tied to it under the premise `K`. -/
abbrev Acted (P : Local Γ → Prop) (K : Prop) (y : G.Answer noRule × G.Mem noRule × Local Γ × G.tallies.State) : Prop :=
  P y.2.2.1 ∧ (K → Tied books y.2.2.1 (y.2.1.tasks · i) (y.2.1.ended i))
theorem side_fades {y} (h : Mild i y) : Leaves (fun r => Fades (hints H a s) x.1 r.2.1) ((side H a s streams st i).rules y x) :=
  leaves_map (rules_fades h) fun _ k => k
theorem leaves_closes {au} (t : K → Tied books x.1 (m.tasks · i) (m.ended i)) :
    Leaves (Acted i books (Fades (hints H a s) x.1) K) (closes (side H a s streams st i) m i au n x) := by
  cases au
  · exact leaves_map (leaves_map (side_fades (y := .closeRun i n) rfl) fun _ h => h) fun _ h => ⟨h, fun k => ((t k).fades h).shut _ _⟩
  · exact ⟨.refl _, fun k => (t k).shut _ _⟩
theorem leaves_speaks {P : Local Γ → Prop} {pk u last root} (f : P x.1) (g : u.Reveals pk.2 → ∀ q, Fades (hints H a s) x.1 q → P q)
    (t : K → Tied books x.1 (m.tasks · i) (m.ended i)) (r : K → Fitted books x.1 u.au n u) :
    Leaves (Acted i books P K) (speaks pk (side H a s streams st i) m i n u last root x) := by
  have put {c : Prop} {d : Decidable c} (k : K) := (t k).put (au := u.au) (n := n) (o := @ite _ c d (some u) none) fun w h => by
    split_ifs at h
    · cases h; exact r k
    · cases h
  simp only [speaks, side, pure_bind]
  refine acts_ite (fun c => ?_) fun c => ?_
  · split
    · rename_i e; cases (Prod.mk.inj e).2; exact ⟨f, put⟩
    · rename_i e; cases (Prod.mk.inj e).2
      exact leaves_mono (leaves_closes (x := (x.1, _)) t) fun _ h => ⟨g c _ h.1, h.2⟩
  · refine leaves_bind (P := fun y : Option G.Dg × Local Γ × G.tallies.State => y.2.1 = x.1) ?_ ?_
    · cases u.check pk.2 with
      | none => rfl
      | some z =>
        simp only [Option.elim]
        split_ifs
        exacts [leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl, rfl]
    · rintro ⟨h, q, w⟩ rfl
      exact ⟨f, put⟩
theorem leaves_fold (zs : List Reply) {y : Robust.Answer noRule × Local Γ × G.tallies.State} (f : Fades (hints H a s) p y.2.1) :
    Leaves (fun y => Fades (hints H a s) p y.2.1) (zs.foldlM (fun y z => (side H a s streams st i).rules (.reply i n z) y.2) y) := by
  induction zs generalizing y with
  | nil => exact f
  | cons z zs ih => rw [List.foldlM_cons]; exact leaves_bind (side_fades (y := .reply i n z) rfl) fun _ h => ih (f.trans h)
theorem leaves_takes {pk u e root} (t : K → Tied books x.1 (m.tasks · i) (m.ended i)) (r : K → Fitted books x.1 u.au n u) :
    Leaves (Acted i books (Fades (hints H a s) x.1) K) (takes oracle (fun z => pure (H z)) pk (side H a s streams st i) m i n u e root x) := by
  unfold takes
  refine leaves_then fun y => acts_ite (fun _ => leaves_closes t) fun _ => ?_
  split
  · exact acts_ite (fun _ => leaves_closes t) fun _ => leaves_speaks (.refl _) (fun _ _ => id) t fun k => (r k).next ..
  · rename_i q l e'
    refine leaves_then fun ch => acts_ite (fun _ => leaves_closes t) fun _ => leaves_bind (leaves_fold _ (.refl x.1)) ?_
    rintro ⟨last, z⟩ f
    dsimp only at f ⊢
    generalize hm : ({ m with ended := _ } : G.Mem noRule) = m'
    have t' (k : K) : Tied books z.1 (m'.tasks · i) (m'.ended i) := by
      subst hm
      refine Tied.fades ⟨(t k).length, (t k).tasks, fun w hw => ?_, (t k).planned⟩ f
      simp only [update_self, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hw
      rcases hw with ⟨b, ⟨lt, -⟩, rfl⟩ | hw
      · obtain ⟨⟨w, hw, e⟩, ad, lay⟩ := (r k).2.1 q l e'
        exact ⟨⟨w, List.mem_of_getElem? hw, e⟩, lt, l, ad, lay b⟩
      · exact (t k).ended w hw
    exact acts_ite (fun _ => ⟨f, fun k => (t' k).shut _ _⟩) fun _ => leaves_speaks f (fun _ _ => f.trans) t' fun k => ((r k).fades f).next ..

theorem leaves_front {y : G.Ask noRule} (hy : Acting i y) (ok : ∀ j r l, y = .start j r l → Admits books r l) (m : G.Mem noRule)
    (x : Local Γ × G.tallies.State) :
    Leaves (Acted i books (fun q => Fades (hints H a s) x.1 q ∨ Opens i ((st.party i).books.map (·.req)) x.1 q)
      (Tied books x.1 (m.tasks · i) (m.ended i)))
      (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s)
        (side H a s streams st i) (.inr y) (m, x)) := by
  have weak {g : J.Code _} (h : Leaves (Acted i books (Fades (hints H a s) x.1) (Tied books x.1 (m.tasks · i) (m.ended i))) g) :
      Leaves (Acted i books (fun q => Fades (hints H a s) x.1 q ∨ Opens i ((st.party i).books.map (·.req)) x.1 q)
        (Tied books x.1 (m.tasks · i) (m.ended i))) g := leaves_mono h fun _ k => ⟨.inl k.1, k.2⟩
  have same {o : G.Answer noRule} := weak (g := pure (o, m, x)) ⟨.refl _, id⟩
  cases y with
  | plain y =>
    cases y <;> simp only [Acting] at hy <;> subst hy <;> simp only [front]
    case closeRun n => exact leaves_map (side_fades (y := .closeRun _ n) rfl) fun _ h => ⟨.inl h, fun k => (k.fades h).shut _ _⟩
    case restart j =>
      refine leaves_map (side_fades (y := .restart j) rfl) fun _ h => ⟨.inl h, fun k => ?_⟩
      have k := k.fades h
      refine ⟨by simpa using k.length, fun au n u e => ?_, by simp, k.planned⟩
      simp [List.getElem?_replicate] at e
    all_goals exact leaves_map (side_fades (by exact rfl)) fun _ h => ⟨.inl h, fun k => k.fades h⟩
  | start j r l =>
    obtain rfl : j = i := hy
    simp only [front]
    split_ifs with c
    swap
    · exact same
    refine leaves_bind (P := fun y => (y.1 = .done ∧ j ∉ G.corrupt ∧ MayStart (alone _ x.1) j r ∧ y.2.1 = startAt x.1 r) ∨
      (y.1 = .refused ∧ y.2 = x)) (leaves_map (rules_start r) fun _ h => h.imp_right fun k => ⟨k.1, Prod.ext k.2 rfl⟩) ?_
    rintro ⟨o, q, w⟩ (⟨rfl, hc, may, rfl⟩ | ⟨rfl, e⟩)
    · have keep : KeepsRuns x.1 (startAt x.1 r) := fun u hu => ⟨u, List.mem_append_left _ hu, rfl, fun _ => rfl⟩
      refine leaves_then fun g => leaves_speaks (x := (startAt x.1 r, w)) (.inr ⟨r, hc, may, c.2.2, rfl⟩) (fun ⟨_, _, _, h⟩ => nomatch h)
        (fun k => ⟨?_, fun au n u e => (k.tasks au n u (add_tasks e)).keeps keep fun z hz => ⟨z, ?_, rfl⟩,
          fun z hz => (k.ended z hz).keeps keep, fun u hu => ?_⟩) fun k => ⟨rfl, fun r' l' e => ?_, nofun⟩
      · simpa [Engine.Mem.add, startAt] using k.length
      · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1).trans hz
      · rcases List.mem_append.1 hu with h | h
        exacts [k.planned u h, List.mem_singleton.1 h ▸ ⟨l, ok _ _ _ rfl⟩]
      · cases e
        exact ⟨⟨_, by rw [k.length]; exact List.getElem?_concat_length, rfl⟩, ok _ _ _ rfl, fun _ => ⟨rfl, rfl⟩⟩
    · cases e; exact same
  | audit j l =>
    obtain rfl : j = i := hy
    simp only [front]; split
    swap
    · exact same
    rename_i z zs e
    refine weak (leaves_bind (side_fades (y := .audit j _) rfl) ?_)
    rintro ⟨o, q⟩ f
    dsimp only at f ⊢
    split
    · rename_i e'; cases (Prod.mk.inj e').2
      refine leaves_then fun g => leaves_speaks f (fun _ _ => f.trans) (fun k => Tied.fades
        ⟨by simpa [Engine.Mem.add] using k.length, fun au n u e => k.tasks au n u (add_tasks e), k.ended, k.planned⟩ f)
        fun k => ⟨rfl, nofun, fun ys h b y hb => ?_⟩
      cases h
      rw [List.getElem?_map, Option.map_eq_some_iff] at hb
      obtain ⟨w, hw, rfl⟩ := hb
      obtain ⟨d, -, hd⟩ := Robust.Proof.mem_of_mapM e w (List.mem_of_getElem? hw)
      have := ((k.fades f).ended w (List.mem_of_find?_eq_some hd))
      have e : (z :: zs).getD b z = w := by rw [List.getD_eq_getElem?_getD, hw]; rfl
      exact e ▸ this
    · rename_i e'; cases (Prod.mk.inj e').2
      exact ⟨f, fun k => k.fades f⟩
  | reply j au n e root list =>
    obtain rfl : j = i := hy
    simp only [front]; split
    swap
    · exact same
    rename_i u hu
    have r (k : Tied books x.1 (m.tasks · j) (m.ended j)) : Fitted books x.1 u.au n u := let h := k.tasks au n u hu; h.1 ▸ h
    refine weak (acts_ite (fun _ => leaves_bind (P := fun y : Option Prop × Local Γ × G.tallies.State => y.2.1 = x.1) ?_ ?_)
      fun _ => leaves_takes id r)
    · cases list with
      | none => rfl
      | some z => exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl
    · rintro ⟨o, q, w⟩ rfl
      exact acts_ite (fun _ => leaves_closes (x := (x.1, w)) id) fun _ =>
        acts_ite (fun _ => ⟨.refl _, fun k => k.shut _ _⟩) fun _ => leaves_takes (x := (x.1, w)) id r
  | _ => exact hy.elim
end Front

/-- After such an ask only party `i` and the seats have moved, and its books stand. -/
theorem leaves_acts {x : G.Ask noRule} (hx : Acting i x) (ok : ∀ j r l, x = .start j r l → Admits (st.party i).books r l) :
    Leaves (fun y => ∃ mind notes tally, y.2 = { st.put i { st.party i with mind := mind, notes := notes } with tally := tally } ∧
    (Fades (hints H a s) (st.party i).mind mind ∨ Opens i ((st.party i).books.map (·.req)) (st.party i).mind mind) ∧
    (Tied (st.party i).books (st.party i).mind (st.party i).notes.tasks (st.party i).notes.ended →
      Tied (st.party i).books mind notes.tasks notes.ended)) (acts H a s streams st i x) :=
  leaves_map (leaves_front hx ok _ _) fun _ h => ⟨_, _, _, rfl, h.1, h.2⟩
end ExactSeeds.Robust.Join.Proof
