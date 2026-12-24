import ExactSeeds.Joined.Proof.CarriesTakesEngine
import ExactSeeds.Joined.Proof.CarriesDefs
import ExactSeeds.Joined.Proof.SignsShape
import ExactSeeds.Joined.Proof.SignsOnly
/-! # The books of the parties against the world with true values -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
namespace Taking
open Classical Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (Call Hash)
open LowerBounds.Exact (law)
open ExactSeeds.Proof (leaves_all leaves_then leaves_map leaves_mono)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {α : Type}
variable (J h) in
abbrev Low := Tape G × J.Inner h × Flags J
variable (J h) in
/-- The world with true values and the oracle of runs. -/
def eng : (c : J.E.Call ⊕ G.Hash) → Low J h → PMF (Common.Two (Call.Ans J.E) Engine.Hash.Ans c × Low J h) :=
  under (watched J h).answer (keeps G.uniform)
theorem law_engine (c : J.E.Call) (w : Low J h) :
    lawWith (eng J h) (engine c) w = (law (watch c w.2)).map fun r => (r.1, w.1, r.2) := by
  refine (lawWith_call _ _ _).trans ?_
  show ((lawWith (watched J h).answer ((·, w.1) <$> call c) w.2).map _) = _
  erw [lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem mem_engine {c : J.E.Call} {K : Call.Ans J.E c → J.Code α} {w : Low J h} {r}
    (hr : r ∈ (lawWith (eng J h) (engine c >>= K) w).support) :
    ∃ y ∈ (law (watch c w.2)).support, r ∈ (lawWith (eng J h) (K y.1) (w.1, y.2)).support := by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [law_engine, PMF.mem_support_map_iff] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨y, hy, hr⟩
theorem eng_inv {I : J.Inner h × Flags J → Prop} (keep : ∀ c w, I w → ∀ r ∈ (law (watch c w)).support, I r.2) (p : J.Code α)
    {w : Low J h} (hw : I w.2) : ∀ r ∈ (lawWith (eng J h) p w).support, I r.2.2 := by
  refine lawWith_inv (Inv := fun v : Low J h => I v.2) (fun x v hv z hz => ?_) p hw
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact lawWith_inv (Inv := I) (fun c v hv z hz => keep c v hv z hz) _ hv y hy
theorem eng_more (p : J.Code α) (w : Low J h) : ∀ r ∈ (lawWith (eng J h) p w).support, More w.2.1.desk r.2.2.1.desk :=
  eng_inv (I := fun v => More w.2.1.desk v.1.desk) (fun c v hv r hr => hv.trans (Label.leaves_closed (watch_more v c) r hr)) p (.refl _)

variable {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair} {streams : J.State → G.H → G.Streams} {st : J.State}
/-- Each book was there before, with this result or with none. -/
def Old (st st' : J.State) : Prop :=
  ∀ j, ∀ B' ∈ (st'.party j).books, ∃ B ∈ (st.party j).books, B'.x = B.x ∧ B'.rid = B.rid ∧ ∀ o ∈ B'.out, o ∈ B.out
theorem Old.refl (st : J.State) : Old st st := fun _ B hB => ⟨B, hB, rfl, rfl, fun _ => id⟩
theorem old_put {i} {p : J.Party} (e : p.books = (st.party i).books) : Old st (st.put i p) :=
  put_all (P := fun j p => ∀ B' ∈ p.books, ∃ B ∈ (st.party j).books, B'.x = B.x ∧ B'.rid = B.rid ∧ ∀ o ∈ B'.out, o ∈ B.out)
    (Old.refl st) (e ▸ Old.refl st i)
/-- The calls that add no book and no result. -/
def Plain : J.Calls → Prop
  | .inl (.inl _) | .inr (.fix ..) | .inr (.approve ..) | .inr (.draw _) | .inr (.join ..) | .inr (.round ..) => True
  | _ => False
theorem host_old {c : J.Calls} (hc : Plain c) : Leaves (fun r => Old st r.2) (host H C a s streams c st) := by
  have fin {i b B} (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) :
      Leaves (fun r => Old st r.2) (ends H C a s st i b B none) := by
    rw [ends_eq none w e]
    refine put_all (P := fun j p => ∀ B' ∈ p.books, ∃ B ∈ (st.party j).books, B'.x = B.x ∧ B'.rid = B.rid ∧
      ∀ o ∈ B'.out, o ∈ B.out) (Old.refl st) fun B' hB' => ?_
    rcases List.mem_or_eq_of_mem_set hB' with c | rfl
    exacts [Old.refl st i B' c, ⟨B, List.mem_of_getElem? e, rfl, rfl, nofun⟩]
  have wait {i b} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).mind.joined b = some true →
      (st.party i).books[b]? = some B → Leaves (fun r => Old st r.2) (k B)) : Leaves (fun r => Old st r.2)
        (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split_ifs with w
    · cases e : (st.party i).books[b]? with
      | none => exact Old.refl st
      | some B => exact hk B w e
    · exact Old.refl st
  rcases c with (z | z) | ask
  · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => Old.refl st
  · exact hc.elim
  cases ask with
  | fix =>
    simp only [host]; split_ifs
    exacts [leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => Old.refl st, Old.refl st]
  | approve => rw [Shape.host_approve]; exact old_put rfl
  | draw =>
    simp only [host]
    refine leaves_then fun o => ?_
    cases o
    exacts [Old.refl st, old_put rfl]
  | join i b y => exact wait fun B w e => leaves_then fun o => by cases o; exacts [fin w e, Old.refl st, Old.refl st]
  | round i b y => exact wait fun B w e => leaves_then fun o => by cases o; exacts [fin w e, Old.refl st, Old.refl st]
  | _ => exact hc.elim
theorem only_roundsAt (x : J.Session) (b : ℕ) : ∀ left r g o, Only Late (x.roundsAt b left r g o)
  | 0, _, _, _ => .map _ (.toAll fun _ _ => trivial)
  | left + 1, _, _, _ => (Only.call (by exact trivial)).bind fun _ => (Only.toAll fun _ _ => by exact trivial).bind fun _ =>
      only_roundsAt x b left ..
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {C : Finset G.H}
  {a : Rho × Mat} {s : Pair} {hid : G.Streams} {u : Left J h a}
theorem mem_step {c r} (hr : r ∈ (left J h H C a s hid c u).support) :
    ∃ y ∈ (lawWith (eng (J a.2) (h a.2)) (host H C a s (moved C hid) c u.1) u.2).support, r = (y.1.1, y.1.2, y.2) :=
  let ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  ⟨y, hy, e.symm⟩
/-- All books hold inputs that meet `S` under their names, and their results are held. -/
def Booked (S : (J a.2).E.Name → Prop) (u : Left J h a) : Prop := Passing u.2.2.1.desk.state.1 ∧
  ∀ j, ∀ B ∈ (u.1.party j).books, S B.x ∧ u.2.2.1.desk.table (.name B.x) = some B.rid ∧
    ∀ o ∈ B.out, u.2.2.1.desk.state.1.holds ((J a.2).holder j) o.digest
/-- The calls of a batch on inputs that meet `S`. -/
def Within (S : (J a.2).E.Name → Prop) (c : (J a.2).Calls) : Prop :=
  Plain c ∨ (∃ i b y, c = .inr (.verdict i b y)) ∨ ∃ i x, S x ∧ c = .inr (.start i x)
theorem booked_step {S} (c) (u : Left J h a) (hc : Within S c) (I : Booked S u) :
    ∀ r ∈ (left J h H C a s hid c u).support, Booked S r.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_step hr
  have more := eng_more _ _ y hy
  have old j (B) (hB : B ∈ (u.1.party j).books) : S B.x ∧ y.2.2.1.desk.table (.name B.x) = some B.rid ∧
      ∀ o ∈ B.out, y.2.2.1.desk.state.1.holds ((J a.2).holder j) o.digest :=
    ⟨(I.2 j B hB).1, more.table _ _ (I.2 j B hB).2.1, fun o ho => more.keeps.holds _ _ ((I.2 j B hB).2.2 o ho)⟩
  refine ⟨more.keeps.passing I.1, ?_⟩
  let P (j : G.H) (p : (J a.2).Party) := ∀ B ∈ p.books, S B.x ∧ y.2.2.1.desk.table (.name B.x) = some B.rid ∧
    ∀ o ∈ B.out, y.2.2.1.desk.state.1.holds ((J a.2).holder j) o.digest
  have same (e : y.1.2 = u.1) j : P j (y.1.2.party j) := e ▸ old j
  rcases hc with hc | ⟨i, b, v, rfl⟩ | ⟨i, x, hx, rfl⟩
  · intro j B' hB'
    obtain ⟨B, hB, e₁, e₂, e₃⟩ := lawWith_leaves (host_old hc) _ y hy j B' hB'
    exact ⟨e₁ ▸ (old j B hB).1, by rw [e₁, e₂]; exact (old j B hB).2.1, fun o ho => (old j B hB).2.2 o (e₃ o ho)⟩
  · simp only [host] at hy
    split_ifs at hy with w
    swap
    · exact same (by rw [mem_lawWith_pure.1 hy])
    cases e : (u.1.party i).books[b]? with
    | none => rw [e] at hy; exact same (by rw [mem_lawWith_pure.1 hy])
    | some B =>
      rw [e] at hy
      obtain ⟨y₁, h₁, hy⟩ := mem_engine hy
      obtain ⟨y₂, h₂, hy⟩ := mem_engine hy
      rw [ends_eq _ w e] at hy
      obtain rfl := mem_lawWith_pure.1 hy
      refine put_all (P := P) old fun B' hB' => ?_
      rcases List.mem_or_eq_of_mem_set hB' with c | rfl
      · exact old i B' c
      · have hB := old i B (List.mem_of_getElem? e)
        refine ⟨hB.1, hB.2.1, fun o ho => ?_⟩
        exact (Label.leaves_closed (watch_more _ _) y₂ h₂).keeps.holds _ _
          ((Label.leaves_closed (watch_more _ _) y₁ h₁).keeps.passing I.1 _ _ _
            (Label.leaves_closed (Label.watch_result _ _ _) y₂ h₂ o ho))
  · simp only [host] at hy
    cases e : (J a.2).request x (u.1.party i).books.length (byName (u.1.party i).books) with
    | none => rw [e] at hy; exact same (by rw [mem_lawWith_pure.1 hy])
    | some q =>
      have l : (u.1.party i).books.length = (u.1.party i).mem.reqs.length := by simp [Party.mem]
      simp only [e, Option.elim_some] at hy
      rw [l, rules_join, ← l, pure_bind] at hy
      split_ifs at hy
      swap
      · exact same (by rw [mem_lawWith_pure.1 hy])
      obtain ⟨⟨o, y₁⟩, h₁, hy⟩ := mem_engine hy
      rcases o with _ | ⟨rid, macs⟩
      · exact same (by rw [mem_lawWith_pure.1 hy])
      obtain rfl := mem_lawWith_pure.1 hy
      refine put_all (P := P) old fun B' hB' => ?_
      rcases List.mem_append.1 hB' with c | c
      · exact old i B' c
      · obtain rfl := List.mem_singleton.1 c
        exact ⟨hx, (watch_takes _ _ _ _ h₁).1 _ _ rfl, nofun⟩
theorem left_more {α : Type} (p : (J a.2).Caller α) (u : Left J h a) :
    ∀ r ∈ (lawWith (left J h H C a s hid) p u).support, More u.2.2.1.desk r.2.2.2.1.desk :=
  lawWith_inv (Inv := fun v : Left J h a => More u.2.2.1.desk v.2.2.1.desk) (fun c v hv r hr => by
    obtain ⟨y, hy, rfl⟩ := mem_step hr
    exact hv.trans (eng_more _ _ y hy)) p (.refl _)
/-- A call of the oracle of batches changes the table alone, which then holds the answer. -/
theorem left_hash {z : (J a.2).E.Hash} {r}
    (hr : r ∈ (lawWith (left J h H C a s hid) (call (R := (J a.2).Answers) (.inl (.inl z))) u).support) :
    r.2.1 = u.1 ∧ r.2.2.2.1.desk.table z = some r.1 ∧ r.2.2.2.1.desk.state = u.2.2.1.desk.state := by
  rw [lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := mem_step hr
  obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
  rw [law_engine, PMF.mem_support_map_iff] at hy'
  obtain ⟨w, hw, rfl⟩ := hy'
  exact ⟨rfl, Label.leaves_closed (watch_hash _ z) w hw⟩
end Taking

open Taking Common in
theorem opens : Opens := by
  intro Γ G J h H E C _ a s hid k' S x z l e _ _ _ r hr
  have inv {α : Type} {T} {p : (J a.2).Caller α} (hp : Only (Within T) p) {u : Left J h a} (I : Booked T u) :=
    hp.inv (h := left J h H C a s hid) (Inv := Booked T) booked_step I
  obtain ⟨r₀, h₀, hr⟩ := mem_lawWith_seq.1 hr
  have b₀ := inv (T := fun _ => False) (p := call (R := (J a.2).Answers) (.inr (.fix (fun _ => x.table) x.streams x.key))) (.call (.inl trivial))
    ⟨fun _ _ _ c => (by cases c), fun _ _ c => (by cases c)⟩ r₀ h₀
  obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr
  have b₁ := inv (.toAll fun _ _ => .inl (by exact trivial)) b₀ r₁ h₁
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  have b₂ := inv (.toAll fun _ _ => .inl (by exact trivial)) b₁ r₂ h₂
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  have t := (left_hash h₃).2.1
  generalize x.name _ = name at h₃ hr t
  have b₃ := inv (p := call (R := (J a.2).Answers) (.inl (.inl (.name name)))) (.call (.inl trivial)) b₂ r₃ h₃
  have b := inv (T := (· = name)) ((Only.toAll fun j _ => .inr (.inr ⟨j, name, rfl, rfl⟩)).bind fun _ =>
    (Only.toAll fun _ _ => .inl (by exact trivial)).bind fun _ => .map _ ((only_roundsAt x 0 ..).mono fun c l => ?_))
    ⟨b₃.1, fun j B hB => (b₃.2 j B hB).1.elim⟩ r hr
  · have t' := (left_more _ _ r hr).table _ _ t
    have e₁ : r.1.1 = r₃.1 := by
      obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr
      rfl
    refine ⟨fun j B hB => ?_, fun p j hj => ?_⟩
    · obtain ⟨rfl, tb, -⟩ := b.2 j B hB
      exact (Option.some.inj (tb.symm.trans t')).trans e₁.symm
    · obtain ⟨B, hB, o, ho, d⟩ := p j hj
      exact d ▸ (b.2 j B (by simp [hB])).2.2 o ho
  · rcases c with (_ | _) | c
    exacts [.inl trivial, l.elim, by cases c <;> first | exact l.elim | exact .inl trivial | exact .inr (.inl ⟨_, _, _, rfl⟩)]
end ExactSeeds.Joined.Proof.Carry
