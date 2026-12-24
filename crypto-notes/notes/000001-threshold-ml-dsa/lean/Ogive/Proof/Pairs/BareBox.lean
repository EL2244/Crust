import Ogive.Proof.Pairs.BareBase
/-! # Making handles and unlocking them, in any box of terms -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
variable {𝒯 : Terms} (G : 𝒯.Table) (late opn : 𝒯.H → Prop)
/-- What making handles keeps. -/
structure Made (τ τ' : 𝒯.State) : Prop where
  written : τ'.written = τ.written
  made : ∀ h ∈ τ.made, h ∈ τ'.made
  shut : ∀ h ∈ τ.shut, h ∈ τ'.shut
  new : ∀ h, late h → h ∈ τ'.made → h ∈ τ.made ∨ h ∈ τ'.shut
variable {late}
theorem Made.refl (τ : 𝒯.State) : Made late τ τ := ⟨rfl, fun _ => id, fun _ => id, fun _ _ => .inl⟩
theorem Made.trans {τ τ' τ'' : 𝒯.State} (h : Made late τ τ') (h' : Made late τ' τ'') : Made late τ τ'' :=
  ⟨h'.written.trans h.written, fun x m => h'.made x (h.made x m), fun x m => h'.shut x (h.shut x m),
    fun x l m => (h'.new x l m).elim (fun m => (h.new x l m).imp_right (h'.shut x)) .inr⟩
theorem Made.still {τ τ' : 𝒯.State} (w : τ'.written = τ.written) (m : τ'.made = τ.made) (u : τ'.shut = τ.shut) : Made late τ τ' :=
  ⟨w, fun _ e => m ▸ e, fun _ e => u ▸ e, fun _ _ e => .inl (m ▸ e)⟩
def makes (L : List 𝒯.H) : Prog 𝒯.Call Call.Reply Unit := L.forM fun h => if opn h then call (Call.bind h) else call (Call.make h)
theorem makes_cons (x : 𝒯.H) (L : List 𝒯.H) :
    makes opn (x :: L) = (if opn x then call (Call.bind x) else call (Call.make x)) >>= fun _ => makes opn L := rfl
theorem noDraw_makes (L : List 𝒯.H) : NoDraw (makes opn L) := by
  induction L with
  | nil => trivial
  | cons x L ih => rw [makes_cons]; exact noDraw_bind (noDraw_ite (noDraw_call _) (noDraw_call _)) fun _ => ih
variable {opn} (apart : ∀ h, late h → ¬ opn h)
include apart
theorem made_one (h : 𝒯.H) (τ : 𝒯.State) : Made late τ (runs true G (if opn h then call (Call.bind h) else call (Call.make h)) τ).2 ∧
    h ∈ (runs true G (if opn h then call (Call.bind h) else call (Call.make h)) τ).2.made := by
  split_ifs with o
  · rw [runs_call G (.bind h), step_snd]
    refine ⟨⟨State.written_bind .., State.made_subset _ _ _ _, fun x m => by rwa [State.shut_bind], fun x l m => .inl ?_⟩, ?_⟩
    · rw [State.made_bind] at m; split_ifs at m
      · exact m
      · exact (List.mem_cons.1 m).resolve_left fun c => apart x l (c ▸ o)
    · rw [State.made_bind]; split_ifs with c
      exacts [c, List.mem_cons_self ..]
  · rw [runs_call G (.make h), step_snd]
    refine ⟨⟨State.written_make .., State.made_subset _ _ _ _, fun x m => ?_, fun x l m => ?_⟩, ?_⟩
    · rw [State.shut_make]; split_ifs
      exacts [m, List.mem_cons_of_mem _ m]
    · rw [State.made_make] at m; rw [State.shut_make]; split_ifs at m ⊢
      · exact .inl m
      · exact (List.mem_cons.1 m).elim (fun c => .inr (c ▸ List.mem_cons_self ..)) .inl
    · rw [State.made_make]; split_ifs with c
      exacts [c, List.mem_cons_self ..]
theorem made_makes (L : List 𝒯.H) (τ : 𝒯.State) : Made late τ (runs true G (makes opn L) τ).2 ∧ ∀ h ∈ L, h ∈ (runs true G (makes opn L) τ).2.made := by
  induction L generalizing τ with
  | nil => exact ⟨.refl τ, nofun⟩
  | cons x L ih =>
    rw [makes_cons, runs_bind]
    obtain ⟨a, b⟩ := made_one G apart x τ
    obtain ⟨c, d⟩ := ih (runs true G (if opn x then call (Call.bind x) else call (Call.make x)) τ).2
    exact ⟨a.trans c, List.forall_mem_cons.2 ⟨c.made x b, d⟩⟩
theorem made_get (L : List 𝒯.H) (τ : 𝒯.State) (h : 𝒯.H) : (runs true G (makes opn L >>= fun _ => call (Call.get h)) τ).1 = val true G h ∧
    Made late τ (runs true G (makes opn L >>= fun _ => call (Call.get h)) τ).2 := by
  rw [runs_bind, runs_call G (.get h)]; exact ⟨rfl, (made_makes G apart L τ).1.trans (.still rfl rfl rfl)⟩
theorem made_look (L : List 𝒯.H) (τ : 𝒯.State) (b : 𝒯.L) : (runs true G (makes opn L >>= fun _ => call (Call.look b)) τ).1 = 𝒯.view b (val true G) ∧
    Made late τ (runs true G (makes opn L >>= fun _ => call (Call.look b)) τ).2 := by
  rw [runs_bind, runs_call G (.look b)]; exact ⟨rfl, (made_makes G apart L τ).1.trans (.still rfl rfl rfl)⟩
theorem made_test (L : List 𝒯.H) (τ : 𝒯.State) (t : 𝒯.T) :
    (runs true G (makes opn L >>= fun _ => call (Call.test t)) τ).1 = decide (𝒯.holds t (val true G)) ∧
    Made late τ (runs true G (makes opn L >>= fun _ => call (Call.test t)) τ).2 := by
  rw [runs_bind, runs_call G (.test t)]; exact ⟨rfl, (made_makes G apart L τ).1.trans (.still rfl rfl rfl)⟩
omit apart
theorem made_ask (τ : 𝒯.State) (z : 𝒯.Z) : (runs true G (call (Call.ask z)) τ).1 = (τ.written z).getD (G.pub z) ∧
    Made late τ (runs true G (call (Call.ask z)) τ).2 := by
  rw [runs_call G (.ask z)]; exact ⟨rfl, .still rfl rfl rfl⟩
theorem made_note (τ : 𝒯.State) (d : 𝒯.D) : Made late τ (runs true G (call (Call.note d)) τ).2 := by
  rw [runs_call G (.note d)]; exact .still rfl rfl rfl
theorem eval_read (T : Tab 𝒯.W) (z : 𝒯.Z) : eval G ((T z).elim (pub z) pure) = (T z).getD (G.pub z) := by cases T z <;> rfl
theorem write_eq {a : 𝒯.Vals} {T : Tab 𝒯.W} {l l' : List 𝒯.H} (e : ∀ h, h ∈ l ↔ h ∈ l')
    (apart : ∀ h ∈ l, ∀ h' ∈ l, 𝒯.point h' a = 𝒯.point h a → h' = h) : write a T l = write a T l' := by
  funext z
  by_cases c : ∃ h ∈ l, 𝒯.point h a = z
  · obtain ⟨h, m, rfl⟩ := c
    rw [write_at T m (apart h m), write_at T ((e h).1 m) fun h' m' => apart h m h' ((e h').2 m')]
  · rw [write_off T fun h m k => c ⟨h, m, k⟩, write_off T fun h m k => c ⟨h, (e h).2 m, k⟩]
/-- To unlock shut handles with cells of their own writes their values. -/
theorem runs_unlock {τ : 𝒯.State} (S : τ.Sound true G) {l : List 𝒯.H} (sh : ∀ h ∈ l, h ∈ τ.shut ∧ 𝒯.own h) {a : 𝒯.Vals}
    (e : ∀ d ∈ l.flatMap fun h => h :: 𝒯.needs h, a d = val true G d) :
    (runs true G (call (Call.unlock (· ∈ l))) τ).2.written = write a τ.written l ∧ (runs true G (call (Call.unlock (· ∈ l))) τ).2.made = τ.made ∧
      ∀ h ∈ τ.shut, h ∉ l → h ∈ (runs true G (call (Call.unlock (· ∈ l))) τ).2.shut := by
  rw [runs_call G (.unlock (· ∈ l)), step_snd, State.written_unlock, State.shut_unlock]
  refine ⟨?_, rfl, fun h m n => List.mem_filter.2 ⟨m, by simpa using n⟩⟩
  rw [write_congr (a := a) (a' := val true G) fun x m => ⟨e _ (List.mem_flatMap.2 ⟨x, m, List.mem_cons_self ..⟩),
    fun d k => e _ (List.mem_flatMap.2 ⟨x, m, List.mem_cons_of_mem _ k⟩)⟩]
  exact write_eq (fun h => ⟨fun m => (by simpa using (List.mem_filter.1 m).2 : h ∈ l ∧ 𝒯.own h).1,
      fun m => List.mem_filter.2 ⟨(sh h m).1, by simpa using And.intro m (sh h m).2⟩⟩)
    fun h m h' m' => (S.lone h (List.mem_filter.1 m).1).2 h' (S.tidy.sub.subset (List.mem_filter.1 m').1)
end Ogive.Terms
