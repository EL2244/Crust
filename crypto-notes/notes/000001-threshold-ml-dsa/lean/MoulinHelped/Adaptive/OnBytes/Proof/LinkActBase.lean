-- Counterpart under static corruption: `MoulinHelped.Proof.LinkActBase`.
import MoulinHelped.Adaptive.Static.Proof.FlowMove
import MoulinHelped.Adaptive.Proof.SaneBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepCall
open Moulin.Proof.Box
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep.Act
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {β : Type} {k : Kit G} {g : Fix'} {s s' : Wires G} {σ σ' σ'' : Mach G} {l : Link G}

theorem runs_and {P P' : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Runs k g P p σ) (h' : Runs k g P' p σ) :
    Runs k g (fun b σ => P b σ ∧ P' b σ) p σ := by
  induction p generalizing σ with
  | ret b => exact ⟨h, h'⟩
  | draw q f ih => exact fun b => ih b (h b) (h' b)
  | ask x f ih => exact ⟨h.1, fun y σ' d e => ih y (h.2 y σ' d e) (h'.2 y σ' d e)⟩
theorem ok_and {p : W G β} {Q Q' : β → Wires G → Mach G → Prop} (h : Ok k g p s σ Q) (h' : Ok k g p s σ Q') :
    Ok k g p s σ fun b s σ => Q b s σ ∧ Q' b s σ := fun e => (runs_and (h e) (h' e)).mono fun y _ r =>
  ⟨r.1.1, by rcases y with ⟨_ | b, s⟩; exacts [r.1.2, ⟨r.1.2, r.2.2⟩]⟩

theorem moves_pure {x : Move G} {z z' z₀ : Stand G} {y : x.Reply} {y₀} (e : (StepCall.move x).answer z = .ret (y₀, z₀))
    (h : Moves g (.move x) z y z') : y = y₀ ∧ z' = z₀ := by
  unfold Moves at h; rw [e] at h; exact Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h)
theorem moves_start {j t} {z z' : Stand G} {y : Response G} (h : Moves g (.move (.start j t)) z y z') :
    y = .quiet ∧ z' = z ∨ y = .sent {} ∧ z' = { z with w := z.w.begun Task.plan j t } ∧ t.Ok ∧ j ∈ t.parties ∪ t.receivers ∧ j ∉ z.fallen := by
  letI := Bad.of z.fallen
  by_cases c : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.w.runs.length < G.maxRuns ∧ (z.s.share t j).isSome = true
  · refine .inr ((moves_pure (by
      simp only [StepCall.answer, Stand.answer, Stand.move, begin_eq]
      exact congrArg (fun r : Response G × World G => (Prog.ret (r.1, { z with w := r.2 }) : X _)) (if_pos c)) h).elim
      fun a b => ⟨a, b, c.1, (mem_sdiff.1 c.2.1).1, ?_⟩)
    have := (mem_sdiff.1 c.2.1).2; rwa [Keep.corrupt_of] at this
  · exact .inl (moves_pure (by
      simp only [StepCall.answer, Stand.answer, Stand.move, begin_eq]
      exact congrArg (fun r : Response G × World G => (Prog.ret (r.1, { z with w := r.2 }) : X _)) (if_neg c)) h)
theorem moves_stop {e a} {z z' : Stand G} {y : Response G} (ha : z.w.runs[e]? = some a) (h : Moves g (.move (.abort e)) z y z') :
    z' = { z with w := { z.w with runs := z.w.runs.set e { a with wait := none } } } ∧ (a.transcript.past = [] → y = .quiet) := by
  obtain ⟨v, u⟩ := moves_pure (by simp only [StepCall.answer, Stand.answer, Stand.move, host, answer_stop, ha]; rfl) h
  exact ⟨u, fun n => v.trans (if_neg fun c => c.2.2.1 n)⟩
theorem moves_wave {e ts msg b} {z z' : Stand G} (h : Moves g (.move (.online (.sign e ts msg))) z (.sent b) z') : ts.Pairwise (· < ·) := by
  by_contra n
  have : (StepCall.move (.online (.sign e ts msg))).answer z = .ret (.quiet, { z with opened := z.opened ++ [] }) := by
    simp only [StepCall.answer, Stand.answer, Stand.move]
    rcases hz : z.s.runs[e]? with _ | a
    · simp only [State.open, hz]; rfl
    · rcases hk : a.result with _ | _ | p <;> simp only [State.open, hz, hk, n, false_and, and_false, if_false] <;> rfl
  cases (moves_pure this h).1
theorem ok_does (x : Vault G) (n : ¬ IsEnc x := by rintro ⟨_, _, ⟨⟩⟩) : Ok k g (down x) s σ fun y s' σ' => s' = s ∧ Does k g x σ y σ' :=
  ok_down (fun _ _ d _ => ⟨rfl, d⟩) fun e => (n e).elim
theorem set_last {α : Type} (L : List α) (a b : α) : (L ++ [a]).set L.length b = L ++ [b] := by simp
theorem places_append (F : Firm k g s σ) (new : ∀ l' ∈ s.links, l'.runBelow ≠ l.runBelow) (c c' : ℕ) (a b : Link G)
    (u : (s.links ++ [l])[c]? = some a) (v : (s.links ++ [l])[c']? = some b) (w : a.runBelow = b.runBelow) : c = c' := by
  have get {n x} (u : (s.links ++ [l])[n]? = some x) : s.links[n]? = some x ∨ n = s.links.length ∧ x = l := by
    rcases lt_or_ge n s.links.length with h | h
    · exact .inl (by rwa [List.getElem?_append_left h] at u)
    · rw [List.getElem?_append_right h, List.getElem?_singleton] at u; split_ifs at u with w
      exact .inr ⟨by omega, (Option.some.inj u).symm⟩
  rcases get u with u' | ⟨e, rfl⟩ <;> rcases get v with v' | ⟨e', rfl⟩
  exacts [F.places _ _ _ _ u' v' w, (new _ (List.mem_of_getElem? u') w).elim, (new _ (List.mem_of_getElem? v') w.symm).elim, e.trans e'.symm]

theorem hashed_len (F : Firm k g s σ) {w p y} (h : Hashed σ w p y) : y.length = 64 := by simpa using congrArg List.length (F.hashes _ h)
theorem chain_len {t p nb rid y n tr st past} (c : Chain g s σ t p nb rid y n tr st past) :
    past.length = (if tr = 0 then n else n + 1) ∧ (tr = 0 → st = 0) ∧ ∃ w q, Hashed σ w q y := by
  induction c with
  | base _ a => exact ⟨rfl, fun _ => rfl, _, _, a⟩
  | pass _ hk _ ih => exact ⟨after_length hk ih.1, fun _ => rfl, ih.2.2⟩
  | view _ _ _ _ _ _ _ _ a _ _ ih => exact ⟨by rw [List.length_cons, ih.1]; split_ifs <;> rfl, ih.2.1, _, _, a.2⟩
  | wave ts _ _ _ _ b _ a _ ih =>
    have := mt List.length_eq_zero_iff.1 b
    exact ⟨by rw [List.length_cons, ih.1, if_pos rfl, if_neg this], fun e => (this e).elim, _, _, a⟩

theorem grows_wire (σ : Mach G) (rosters : s.committees ⊆ s'.committees) (barred : s.barred ⊆ s'.barred) (recs : s'.stored = s.stored)
    (o : ∀ x, x ∈ origins s' ↔ x ∈ origins s) (r : ∀ e, Replied s e → Replied s' e) : Grows s σ s' σ :=
  { Grows.refl s σ with
    rosters := rosters, barred := barred, recs := recs ▸ fun _ m => m, origins := fun x m => (o x).2 m
    fresh := fun x m => .inl ((o x).1 m), replied := fun e _ => r e }
theorem rides_same (i : Inv k g s σ) (h : Grows s σ s' σ) {l} (m : l ∈ s.links) : Rides g s' σ l :=
  (i.2 l m).mono i.1 h (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl
theorem inv_close (i : Inv k g s σ) {c} (e : s.links[c]? = some l) : let s' := { s with links := s.links.set c { l with isOpen := false } }
    Inv k g s' σ ∧ Grows s σ s' σ ∧ ∀ l' ∈ s'.links, l'.isOpen → l'.runBelow ≠ l.runBelow := by
  intro s'
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have o : origins s' = origins s := by
    simp only [origins, s', List.map_set]
    exact List.ext_getElem? fun n => by
      rw [List.getElem?_set]; split_ifs with u v
      · rw [← u, List.getElem?_map, e]; rfl
      · simp only [List.length_map] at v; omega
      · rfl
  have get {n l'} (u : s'.links[n]? = some l') : n = c ∧ l' = { l with isOpen := false } ∨ n ≠ c ∧ s.links[n]? = some l' := by
    simp only [s', List.getElem?_set] at u; split_ifs at u with v
    exacts [.inl ⟨v.symm, (Option.some.inj u).symm⟩, .inr ⟨Ne.symm v, u⟩]
  have h : Grows s σ s' σ := grows_wire σ (fun _ m => m) (fun _ m => m) rfl (fun _ => by rw [o]) fun e' r l' m a b => by
    obtain ⟨n, u⟩ := List.getElem?_of_mem m
    rcases get u with ⟨-, rfl⟩ | ⟨-, u⟩
    exacts [rfl, r l' (List.mem_of_getElem? u) a b]
  refine ⟨⟨i.1.grow h i.1.calm (made := fun _ m => .inl (o ▸ m)) (places := .inr fun n n' a b u v w => ?_)
    (brief := .inr (i.1.brief_set (i.1.brief l (List.mem_of_getElem? e))))
    (fell := .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ m => o ▸ m⟩), fun l' m => ?_⟩, h, fun l' m op w => ?_⟩
  · rcases get u with ⟨rfl, rfl⟩ | ⟨-, u'⟩ <;> rcases get v with ⟨e', rfl⟩ | ⟨-, v'⟩
    exacts [e'.symm, i.1.places _ _ _ _ e v' w, e' ▸ i.1.places _ _ _ _ u' e w, i.1.places _ _ _ _ u' v' w]
  · obtain ⟨n, u⟩ := List.getElem?_of_mem m
    rcases get u with ⟨-, rfl⟩ | ⟨-, u⟩
    · have := (rides_same i h (List.mem_of_getElem? e)).2
      refine ⟨nofun, ?_⟩
      rcases ha : l.runBelow with e' | e' <;> simp only [ha, Sum.elim] at this ⊢
      · exact ⟨this.1, this.2.1, nofun⟩
      · obtain ⟨a, m, b1, b2, b3, b4, b5, b6, b7, b9, -⟩ := this
        exact ⟨a, m, b1, by rw [← ha]; exact b2, b3, b4, b5, b6, fun p => ⟨(b7 p).1, (b7 p).2.1, trivial, (b7 p).2.2.2⟩, b9, nofun⟩
    · exact rides_same i h (List.mem_of_getElem? u)
  · obtain ⟨n, u⟩ := List.getElem?_of_mem m
    rcases get u with ⟨-, rfl⟩ | ⟨d, u'⟩
    · cases op
    · exact d (i.1.places _ _ _ _ u' e w)

def Same (σ σ' : Mach G) : Prop :=
  lg σ' = lg σ ∧ (sh σ').edges = (sh σ).edges ∧ (sh σ').made = (sh σ).made ∧ (sh σ').tagged = (sh σ).tagged
theorem Same.trans (a : Same σ σ') (b : Same σ' σ'') : Same σ σ'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩
theorem same_of (e : σ'.1 = σ.1) : Same σ σ' := by unfold Same lg sh; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem ok_nonce (i : Inv k g s σ) : Ok k g (down (.sec .nonce)) s σ fun y s' σ' => s' = s ∧ Still k g s σ σ' ∧ σ'.1 = σ.1 ∧
    y.length = 64 ∧ integer y ∉ σ.2.seen ∧ integer y ∈ σ'.2.seen := ok_down fun y σ' d x => by
  obtain ⟨⟨z, ⟨a1, a2⟩, a3⟩, a4⟩ := d
  have n := note_calm (x := .sec .nonce) (y := y) i.1.calm trivial trivial
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a4
  have h := grows_aside (σ := σ) (σ' := (σ.1, σ.2.note σ.1.1 σ.1.2.1 (.sec .nonce) y)) s rfl (fun _ m => m) (List.subset_cons_self ..)
    (fun _ m => m) (fun _ m => m) List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl (fun _ m => m) fun _ m => m
  refine ⟨rfl, still_of i h rfl rfl rfl (i.1.grow h ⟨i.1.calm.1, n⟩), rfl, a2, fun m => x (.inr (.inr ?_)), List.mem_cons_self⟩
  simp [Watch.note, m]
theorem get_old {α : Type} {L : List α} {x a : α} {n : ℕ} (u : (L ++ [x])[n]? = some a) : L[n]? = some a ∨ n = L.length ∧ x = a := by
  rcases lt_or_ge n L.length with l | l
  · exact .inl (by rwa [List.getElem?_append_left l] at u)
  · rw [List.getElem?_append_right l, List.getElem?_singleton] at u; split_ifs at u with w
    exact .inr ⟨by omega, Option.some.inj u⟩
theorem ok_seed (i : Inv k g s σ) : Ok k g (down (.sec .seed)) s σ fun y s' σ' => s' = s ∧ Still k g s σ σ' ∧ Same σ σ' ∧
    y = (sh σ).names.length ∧ y ∈ σ'.2.seeded ∧ y < (sh σ').names.length ∧ (sh σ').namesOf[y]? = some (sh σ).owner ∧ y ∉ σ'.2.out ∧
    (sh σ').owner = (sh σ).owner := ok_down fun y σ' d _ => by
  obtain ⟨⟨z, ⟨a1, a2⟩, a3⟩, a4⟩ := d
  have n := note_calm (x := .sec .seed) (y := y) i.1.calm trivial trivial
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a2; obtain rfl := a3; obtain rfl := a4
  have h := grows_aside (σ := σ) (σ' := ((σ.1.1, { σ.1.2.1 with names := σ.1.2.1.names ++ [.inl σ.1.2.1.names.length], namesOf := σ.1.2.1.namesOf ++ [σ.1.2.1.owner] }, σ.1.2.2),
    σ.2.note σ.1.1 σ.1.2.1 (.sec .seed) σ.1.2.1.names.length)) s rfl (fun _ m => m) (fun _ m => m) (List.subset_cons_self ..)
    (fun _ m => m) List.prefix_rfl List.prefix_rfl (List.prefix_append ..) List.prefix_rfl (fun _ m => m) (fun _ m => m)
    (namesOf := List.prefix_append ..)
  have N := i.1.names
  have L := i.1.fell
  have len : σ.1.2.1.namesOf.length = σ.1.2.1.names.length := L.lens.2.2
  refine ⟨rfl, still_of i h rfl rfl rfl (i.1.grow h ⟨i.1.calm.1, n⟩ (names := .inr ⟨fun x m => ⟨(N.1 x m).1.trans_le h.names.length_le,
    fun u => ?_, (N.1 x m).2.2⟩, fun c u => ?_⟩) (fell := .inr ⟨L.wire, L.bears, L.down, ⟨L.lens.1, L.lens.2.1, ?_⟩, L.shown, L.told, L.pairs,
      fun n c h' u v => ?_, fun c m => ?_, fun w m => ?_⟩)), ⟨rfl, rfl, rfl, rfl⟩, rfl, List.mem_cons_self, by simp, ?_,
    fun m => (L.out _ m).1.ne rfl, rfl⟩
  · rcases List.mem_cons.1 u with u | u
    exacts [(N.1 x m).1.ne u, (N.1 x m).2.1 u]
  · rcases List.mem_cons.1 u with rfl | u
    exacts [by simp, (N.2 c u).trans_le h.names.length_le]
  · simp only [sh, List.length_append, List.length_singleton, len]
  · rcases get_old u with u' | ⟨e', u'⟩
    · rcases get_old v with v | ⟨e, -⟩
      · exact (L.names n c h' u' v).imp_left fun x => ⟨List.mem_cons_of_mem _ x.1, x.2⟩
      · have := (List.getElem?_eq_some_iff.1 u').1; omega
    · obtain rfl := Sum.inl.inj u'; exact .inl ⟨List.mem_cons_self, e'⟩
  · obtain ⟨b1, b2, b3⟩ := L.out c m
    refine ⟨b1.trans_le h.names.length_le, fun u => ?_, b3⟩
    rcases List.mem_cons.1 u with u | u
    · exact (b1.ne u).elim
    · exact (b2 u).imp fun _ x => ⟨x.1, get_of_prefix h.namesOf x.2⟩
  · obtain ⟨b1, b2, y, my, b3, b4⟩ := L.wides w m
    exact ⟨List.mem_cons_of_mem _ b1, b2, y, my, b3, get_of_prefix h.namesOf b4⟩
  · show (σ.1.2.1.namesOf ++ [σ.1.2.1.owner])[σ.1.2.1.names.length]? = _
    rw [← len]; simp
theorem same_enc (i : Inv k g s σ) (h : Party G ⊕ Bytes) : Ok k g (down (.sec (.enc h))) s σ fun r _ σ' => Same σ σ' ∧ (sh σ').owner = (sh σ).owner ∧
    ∀ x ∈ r, ∀ h', h = .inl h' → ∃ o, (sh σ).owner = some o ∧ (sh σ').kems[x.2]? = some (.inl (sh σ).cts.length) ∧
      (sh σ').cts[(sh σ).cts.length]? = some (h', x.1) ∧ (sh σ').caps[(sh σ).cts.length]? = some (o, []) :=
  ok_down (fun r σ' d _ => by
    obtain ⟨-, a1, a3⟩ := d.1
    have len : σ.1.2.1.caps.length = σ.1.2.1.cts.length := i.1.fell.lens.1
    rcases a1 with ⟨rfl, e⟩ | ⟨ct, -, rfl, e⟩
    · unfold Same sh; rw [e]; exact ⟨⟨a3, rfl, rfl, rfl⟩, rfl, by simp⟩
    · rcases h with h | h
      · obtain ⟨o, e1, -, -, e⟩ := e
        unfold Same sh; rw [e]
        refine ⟨⟨a3, rfl, rfl, rfl⟩, rfl, ?_⟩
        rintro _ ⟨⟩ _ ⟨⟩
        exact ⟨o, e1, by simp, by simp, by rw [← len]; simp⟩
      · obtain ⟨b, e⟩ := e; unfold Same sh; rw [e]; exact ⟨⟨a3, rfl, rfl, rfl⟩, rfl, nofun⟩) fun _ => i.1.calm.1
end MoulinHelped.Adaptive.OnBytes.Linking.Keep.Act
