import Sylvanite.Proof.Math.Final.WorldTools
/-! Steps between the worlds that hold in every model that is an average over fixed functions. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type}
namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {H : ∀ q, R q} {c c' : S.Cfg}
  {M : Model Q R} {α τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)

/-! ### Looking keys up, values and hash queries -/

theorem look_some {K : List (Option S.Key)} {nm sk i} (h : look K nm = some (sk, i)) :
    ∃ pk, K.getD i none = some (sk, pk, nm) := by
  simp only [look, find, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, k, hk, e⟩ := h
  cases e
  obtain ⟨hl, h₁, -⟩ := List.idxOf?_eq_some_iff.1 hj
  simp only [List.length_map] at hl
  simp only [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some] at h₁ hk ⊢
  cases hK : K[i] with
  | none => simp [hK] at hk
  | some a =>
    simp only [hK, Option.map_some, Option.some.injEq] at h₁ hk
    subst h₁ hk
    exact ⟨a.2.1, rfl⟩

theorem look_isSome {K : List (Option S.Key)} {i k} (h : K.getD i none = some k) :
    ∃ a, look K k.2.2 = some a := by
  have hm : some k ∈ K := by
    rw [List.getD_eq_getElem?_getD] at h
    cases e : K[i]? with
    | none => simp [e] at h
    | some a => simp only [e, Option.getD_some] at h; exact h ▸ List.mem_of_getElem? e
  have : some k.2.2 ∈ K.map (·.map (·.2.2)) := List.mem_map.2 ⟨_, hm, rfl⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 this)
  obtain ⟨hl, h₁, -⟩ := List.idxOf?_eq_some_iff.1 hj
  simp only [List.length_map] at hl
  simp only [List.getElem_map, Option.map_eq_some_iff] at h₁
  obtain ⟨a, ha, -⟩ := h₁
  refine ⟨(a.1, j), ?_⟩
  simp [look, find, hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, ha]

theorem Distinct.index {all : List S.Drawn} (h : S.Distinct all) {i j a b}
    (hi : (all.map Prod.snd).getD i none = some a) (hj : (all.map Prod.snd).getD j none = some b)
    (e : a.2.2 = b.2.2) : i = j := by
  unfold Distinct at h
  induction all generalizing i j with
  | nil => simp at hi
  | cons k ks ih =>
    have mem : ∀ {n c}, (ks.map Prod.snd).getD n none = some c →
        c.2.2 ∈ ks.filterMap fun k => k.2.map (·.2.2) := fun {n c} hc => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hc
      cases e : ks[n]? with
      | none => simp [e] at hc
      | some d =>
        simp only [e, Option.map_some, Option.getD_some] at hc
        exact List.mem_filterMap.2 ⟨d, List.mem_of_getElem? e, by simp [hc]⟩
    cases i <;> cases j <;>
      simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at hi hj
    · rfl
    · rw [List.filterMap_cons_some (by rw [hi]; rfl), List.nodup_cons] at h
      exact h.1 (e.symm ▸ mem hj :) |>.elim
    · rw [List.filterMap_cons_some (by rw [hj]; rfl), List.nodup_cons] at h
      exact h.1 (e ▸ mem hi :) |>.elim
    · refine congrArg _ (ih ?_ hi hj)
      exact h.sublist ((List.sublist_cons_self k ks).filterMap _)

/-- The keys given out are those of `all`. -/
def Within (all : List S.Drawn) (ks : List (Option S.Key)) : Prop :=
  ∀ i k, ks.getD i none = some k → (all.map Prod.snd).getD i none = some k

theorem within_step {m w s₀} {all : List S.Drawn} (ks) (h : Within all ks) :
    Within all (ks ++ [none]) ∧ ∀ d ∈ (((⟨m, w, fun n => pure all[n]?, s₀⟩ : S.Cfg).draw
      ks.length).eval H).support, Within all (ks ++ [d.bind Prod.snd]) := by
  have key : ∀ o : Option S.Key, (∀ k, o = some k → (all.map Prod.snd).getD ks.length none = some k) →
      Within all (ks ++ [o]) := fun o ho i k hk => by
    rcases lt_trichotomy i ks.length with l | rfl | l
    · exact h i k (by rwa [List.getD_append _ _ _ _ l] at hk)
    · exact ho k (by simpa using hk)
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hk; cases hk
  refine ⟨key _ (by simp), fun d hd => key _ fun k hk => ?_⟩
  obtain rfl : d = all[ks.length]? := by simpa using hd
  cases e : all[ks.length]? <;> simp_all [List.getD_eq_getElem?_getD]

theorem vals_eq (hm : c.mode ≠ .real) (hm' : c'.mode ≠ .real) (ks) : Vals (L := L) H c c' ks Eq :=
  ⟨fun p f f' _ h => by
    rw [eval_valW hm, eval_valW hm', h]; exact Lift.refl _ fun _ _ => ⟨rfl, rfl⟩,
  fun p f f' _ h => by rw [eval_valW hm, eval_valW hm', h]; exact Lift.refl (Φ := fun o o' : Bytes × Fn => o.2 = o'.2) _ fun _ _ => rfl⟩

theorem upToFn_eq {s s' : S.World X} (h : UpToFn Eq s s') : s' = { s with fp := s'.fp } := by
  rw [h.1, ← h.2]

/-- Hash queries with the same keys searched. -/
theorem hash_lift {q : Q} {Φ : R q × S.World X → R q × S.World X → Prop} {s s' : S.World X}
    (hk : c.search s.keys = c'.search s'.keys) (h0 : Φ (H q, s) (H q, s'))
    (h : ∀ q' p, Lift Φ 0 (S.tailW L H c.mode c.watch q q' p s) (S.tailW L H c'.mode c'.watch q q' p s')) :
    Lift Φ 0 ((S.hashW L X c q s).eval H) ((S.hashW L X c' q s').eval H) := by
  rw [eval_hashW, eval_hashW, hk]
  generalize Option.bind _ _ = a
  rcases a with _ | a
  · exact Lift.pure h0
  · exact Lift.bind_same _ fun
      | none, _ => Lift.pure h0
      | some q', _ => h q' _

/-- Two modes that take the same branch. -/
theorem tail_same {m m' w w' q q' p} {s s' : S.World X} (hs : UpToFn Eq s s')
    (hh : Taken L H m w q q' ↔ Taken L H m' w' q q')
    (hb : (m = .real ∨ (m ≠ .inf ∧ !(S.pay s p).1)) ↔ (m' = .real ∨ (m' ≠ .inf ∧ !(S.pay s p).1))) :
    Lift (fun o o' => o.1 = o'.1 ∧ UpToFn Eq o.2 o'.2) 0
      (S.tailW L H m w q q' p s) (S.tailW L H m' w' q q' p s') := by
  rw [upToFn_eq hs]
  by_cases h₁ : Taken L H m w q q'
  · by_cases h₂ : m = .real ∨ (m ≠ .inf ∧ !(S.pay s p).1)
    · rw [tailW_stop h₁ h₂, tailW_stop (s := { s with fp := s'.fp }) (hh.1 h₁) (hb.1 h₂)]
      exact Lift.pure ⟨rfl, rfl, rfl⟩
    · rw [tailW_rand h₁ h₂, tailW_rand (s := { s with fp := s'.fp }) (hh.1 h₁) (mt hb.2 h₂)]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
  · rw [tailW_miss h₁, tailW_miss (mt hh.2 h₁)]
    exact Lift.pure ⟨rfl, rfl, rfl⟩

theorem tail_refused {m w q q' p} {s : S.World X} (h : Taken L H m w q q') (hp : (S.pay s p).1 = false) :
    ∀ o ∈ (S.tailW L H m w q q' p s).support, o.2.fn.refused := fun b hb => by
  have hr : (S.pay s p).2.refused := by simp [refused_pay, hp]
  by_cases h₂ : m = .real ∨ (m ≠ .inf ∧ !(S.pay s p).1)
  · rw [tailW_stop h h₂, PMF.mem_support_pure_iff] at hb; subst hb; exact hr
  · rw [tailW_rand h h₂] at hb
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    exact (mem_rand ha).2.1.trans hr

/-! ### The limit -/

section
variable (all : List S.Drawn) (A : M.Adv Srv (Srv.Ans Leak) α)

/-- With and without the limit, until a refusal. -/
theorem at_inf_lim {m m' : Mode} (hm : m = .inf ∨ m = .lim) (hm' : m' = .inf ∨ m' = .lim) :
    Lift (fun o o' => o'.2.fn.refused ∨ (o.1 = o'.1 ∧ o.2.fn = o'.2.fn)) 0
      (under e t H (S.world L X (S.ahead m false all) A))
      (under e t H (S.world L X (S.ahead m' false all) A)) := by
  have n : m ≠ .real ∧ m ≠ .out := by rcases hm with rfl | rfl <;> simp
  have n' : m' ≠ .real ∧ m' ≠ .out := by rcases hm' with rfl | rfl <;> simp
  refine (world_lift (L := L) (X := X) (H := H) (c := S.ahead m false all) (c' := S.ahead m' false all) e t
    (Ψ := Eq) (fun _ => True) (fun _ => False) (·.fn.refused) (fun _ _ => False.elim)
    stepW_refused ⟨trivial, rfl⟩ (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) (fun _ => rfl) (fun _ _ => vals_eq n.1 n'.1 _) ?_ A).mono
    (fun a b h => (h.resolve_left id).imp_right fun h => ⟨h.1, h.2.2⟩) le_rfl
  intro q s s' hs _ _ _
  refine hash_lift rfl (.inr (.inr ⟨rfl, hs⟩)) fun q' p => ?_
  show Lift _ 0 (S.tailW L H m false q q' p s) (S.tailW L H m' false q q' p _)
  have hh : Taken L H m false q q' ↔ Taken L H m' false q q' := by simp [Taken, n.2, n'.2]
  by_cases h₁ : Taken L H m false q q' ∧ (S.pay s p).1 = false
  · exact Lift.of_forall fun a _ b hb => .inr (.inl (tail_refused (hh.1 h₁.1)
      (by rw [upToFn_eq hs]; exact h₁.2) b hb))
  by_cases h₂ : Taken L H m false q q'
  · have hp : (S.pay s p).1 = true := by simpa [h₂] using h₁
    exact (tail_same hs hh (by simp [hp, n.1, n'.1])).mono (fun _ _ h => .inr (.inr h)) le_rfl
  · rw [tailW_miss h₂, tailW_miss (mt hh.2 h₂), flagW_false, flagW_false]
    exact Lift.pure (.inr (.inr ⟨rfl, hs⟩))

/-- Looking for false positives changes nothing else. -/
theorem at_watch {m : Mode} (hm : m ≠ .out) (w w' : Bool) :
    Lift (fun o o' => o.1 = o'.1 ∧ UpToFn Eq o.2 o'.2) 0
      (under e t H (S.world L X (S.ahead m w all) A))
      (under e t H (S.world L X (S.ahead m w' all) A)) := by
  refine (world_lift (L := L) (X := X) (H := H) (c := S.ahead m w all) (c' := S.ahead m w' all) e t
    (Ψ := Eq) (fun _ => True) (fun _ => False) (fun _ => False) (fun _ _ => False.elim)
    (fun _ _ => False.elim) ⟨trivial, rfl⟩ (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) (fun _ => rfl) (fun _ _ => ⟨?_, ?_⟩) ?_ A).mono
    (fun a b h => (h.resolve_left id).resolve_left id) le_rfl
  · rintro p f _ - rfl; exact Lift.refl _ fun _ _ => ⟨rfl, rfl⟩
  · rintro p f _ - rfl; exact Lift.refl (Φ := fun o o' : Bytes × Fn => o.2 = o'.2) _ fun _ _ => rfl
  intro q s s' hs _ _ _
  refine hash_lift rfl (.inr (.inr ⟨rfl, hs⟩)) fun q' p => ?_
  exact (tail_same (m := m) (m' := m) hs (by simp [Taken, hm]) .rfl).mono
    (fun _ _ h => .inr (.inr h)) le_rfl

/-- Telling last queries by their outputs differs only at a false positive. -/
theorem at_lim_out :
    Lift (fun o o' => o.2.fp ∨ (o.1 = o'.1 ∧ o.2.fn = o'.2.fn)) 0
      (under e t H (S.world L X (S.ahead .lim true all) A))
      (under e t H (S.world L X (S.ahead .out true all) A)) := by
  refine (world_lift (L := L) (X := X) (H := H) (c := S.ahead .lim true all) (c' := S.ahead .out true all) e t
    (Ψ := Eq) (fun _ => True) (·.fp) (fun _ => False) stepW_fp
    (fun _ _ => False.elim) ⟨trivial, rfl⟩ (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) (fun _ => rfl)
    (fun _ _ => vals_eq (by simp [ahead]) (by simp [ahead]) _) ?_ A).mono
    (fun a b h => h.imp_right fun h => (h.resolve_left id).imp_right (·.2)) le_rfl
  intro q s s' hs _ _ _
  refine hash_lift rfl (.inr (.inr ⟨rfl, hs⟩)) fun q' p => ?_
  show Lift _ 0 (S.tailW L H .lim true q q' p s) (S.tailW L H .out true q q' p _)
  by_cases h₁ : Taken L H .lim true q q' ↔ Taken L H .out true q q'
  · exact (tail_same hs h₁ (by simp)).mono (fun _ _ h => .inr (.inr h)) le_rfl
  have h₂ : q' ≠ q ∧ L.out q' (H q') = L.out q (H q) := by
    by_cases h : q' = q
    · subst h; simp [Taken] at h₁
    · simpa [Taken, h] using h₁
  rw [tailW_miss (by simpa [Taken] using h₂.1)]
  refine Lift.of_forall fun a ha _ _ => .inl ?_
  rw [PMF.mem_support_pure_iff] at ha; subst ha
  simp [flagW, h₂]

/-- A last query of a key that was not given out is refused. -/
theorem at_own_lim (hd : S.Distinct all) :
    Lift (fun o o' => o'.2.fn.refused ∨ o.1 = o'.1) 0
      (under e t H (S.world L X (S.own .lim all) A))
      (under e t H (S.world L X (S.ahead .lim false all) A)) := by
  refine (world_lift (L := L) (X := X) (H := H) (c := S.own .lim all) (c' := S.ahead .lim false all) e t
    (Ψ := Eq) (Within all) (fun _ => False) (·.fn.refused) (fun _ _ => False.elim)
    stepW_refused ⟨fun _ _ h => (by simp at h), rfl⟩ within_step (fun _ => rfl)
    (fun _ _ => vals_eq (by simp [own]) (by simp [ahead]) _) ?_ A).mono
    (fun a b h => (h.resolve_left id).imp_right (·.1)) le_rfl
  intro q s s' hs hi _ _
  rw [eval_hashW, eval_hashW]
  have h0 := Lift.pure (Φ := fun o o' : R q × S.World X =>
    False ∨ o'.2.fn.refused ∨ (o.1 = o'.1 ∧ UpToFn Eq o.2 o'.2)) (a := (H q, s)) (b := (H q, s'))
    (.inr (.inr ⟨rfl, hs⟩))
  rcases L.parse q with _ | ⟨nm, tx⟩
  · exact h0
  simp only [Option.bind_some, own, ahead, id]
  rcases h₁ : look s.keys nm with _ | ⟨sk, i⟩
  · rcases h₂ : look (all.map Prod.snd) nm with _ | ⟨sk, i⟩
    · exact h0
    refine Lift.bind_right fun
      | none, _ => h0
      | some q', _ => ?_
    obtain ⟨pk, hk⟩ := look_some h₂
    have dead : s.keys.getD i none = none := by
      by_contra hn
      obtain ⟨k, hk'⟩ := Option.ne_none_iff_exists'.1 hn
      obtain rfl := Option.some.inj ((hi i k hk').symm.trans hk)
      obtain ⟨a, ha⟩ := look_isSome hk'
      rw [h₁] at ha; cases ha
    have hp : S.pay s' (i, tx) = (false, { s'.fn with refused := true }) := by
      rw [upToFn_eq hs]; simp only [pay, dead]; rfl
    simp only [Option.elim]
    by_cases h₃ : Taken L H .lim false q q'
    · rw [tailW_stop h₃ (by simp [hp]), hp]
      exact Lift.pure (.inr (.inl rfl))
    · rw [tailW_miss h₃, flagW_false]; exact h0
  · obtain ⟨pk, hk⟩ := look_some h₁
    obtain ⟨⟨sk', j⟩, h₂⟩ := look_isSome (hi _ _ hk)
    obtain ⟨pk', hk'⟩ := look_some h₂
    obtain rfl := hd.index (hi _ _ hk) hk' rfl
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((hi _ _ hk).symm.trans hk'))
    rw [show look (all.map Prod.snd) nm = _ from h₂]
    exact Lift.bind_same _ fun
      | none, _ => h0
      | some q', _ => (tail_same hs .rfl .rfl).mono (fun _ _ h => .inr (.inr h)) le_rfl

/-- The tables agree where a key of `all` has no last query. -/
def Junk (L : S.Last) (H : ∀ q, R q) (all : List S.Drawn) (f f' : Fn) : Prop :=
  ∀ p k, (all.map Prod.snd).getD p.1 none = some k → Gives H (L.point k.1 p.2.1 p.2.2) none →
    f.table.get p = f'.table.get p

theorem rand_junk {all : List S.Drawn} {f f' p} (h : Junk L H all f f')
    (hp : f.table.get p = f'.table.get p) :
    Lift (fun o o' => o.1 = o'.1 ∧ Junk L H all o.2 o'.2) 0 (S.rand p f) (S.rand p f') := by
  unfold rand
  cases e : f'.table.get p with
  | some y =>
    rw [ro_of_some _ (hp.trans e), ro_of_some _ e, PMF.pure_map, PMF.pure_map]
    exact Lift.pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none _ (hp.trans e), ro_of_none _ e, PMF.map_comp, PMF.map_comp]
    refine Lift.of_map _ _ _ fun y _ => ⟨rfl, fun p' k hk hg => ?_⟩
    by_cases n : p' = p
    · subst n; simp
    · simpa [Log.get_cons_ne n] using h p' k hk hg

theorem mem_hashW_real (hm : c.mode = .real) {q s o} (h : o ∈ ((S.hashW L X c q s).eval H).support) :
    o.1 = H q ∧ o.2.fn.table = s.fn.table := by
  rw [eval_hashW] at h
  generalize Option.bind _ _ = a at h
  rcases a with _ | a
  · simp at h; simp [h]
  simp only [Option.elim, PMF.mem_support_bind_iff] at h
  obtain ⟨_ | q', -, h⟩ := h
  · simp at h; simp [h]
  dsimp only at h
  by_cases h₁ : Taken L H c.mode c.watch q q'
  · rw [tailW_stop h₁ (.inl hm), PMF.mem_support_pure_iff] at h; subst h
    exact ⟨rfl, pay_table ..⟩
  · rw [tailW_miss h₁, PMF.mem_support_pure_iff] at h; subst h
    exact ⟨rfl, rfl⟩

theorem at_own_real (hL : S.LastLaws L H) (w : Bool) :
    Lift (fun o o' => o.1 = o'.1 ∧ o.2.keys = o'.2.keys ∧ o.2.claims = o'.2.claims) 0
      (under e t H (S.world L X (S.own .real all) A))
      (under e t H (S.world L X (S.ahead .real w all) A)) := by
  refine (world_lift (L := L) (X := X) (H := H) (c := S.own .real all) (c' := S.ahead .real w all) e t
    (Ψ := Junk L H all) (Within all) (fun _ => False) (fun _ => False)
    (fun _ _ => False.elim) (fun _ _ => False.elim) ⟨fun _ _ h => (by simp at h), fun _ _ _ _ => rfl⟩ within_step (fun _ => rfl)
    (fun ks hi => ⟨?_, ?_⟩) ?_ A).mono (fun a b h => ?_) le_rfl
  · intro p f f' hp hf
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hp
    obtain ⟨o, ho, -⟩ := hL.point k.1 p.2.1 p.2.2
    simp only [valW, own, ahead, id, hk, hi _ _ hk, eval_bind, ho, PMF.pure_bind]
    cases o with
    | none => simp only [eval_coin]; exact rand_junk hf (hf p k (hi _ _ hk) ho)
    | some q' => simpa using Lift.pure ⟨rfl, hf⟩
  · intro p f f' hp hf
    simp only [valW, own, ahead, id, hp, eval_coin]
    have out : (∀ k, (all.map Prod.snd).getD p.1 none = some k →
        ¬ Gives H (L.point k.1 p.2.1 p.2.2) none) → ∀ g g' : Fn,
        (∀ p', p' ≠ p → g.table.get p' = f.table.get p') →
        (∀ p', p' ≠ p → g'.table.get p' = f'.table.get p') → Junk L H all g g' :=
      fun n g g' a b p' k hk hg => by
        have : p' ≠ p := fun e => n k (e ▸ hk) (e ▸ hg)
        rw [a p' this, b p' this, hf p' k hk hg]
    cases hk : (all.map Prod.snd).getD p.1 none with
    | none =>
      simp only [eval_coin]
      exact Lift.of_forall fun a ha b hb =>
        out (fun k h => by rw [hk] at h; cases h) _ _ (mem_rand ha).2.2 (mem_rand hb).2.2
    | some k =>
      obtain ⟨o, ho, -⟩ := hL.point k.1 p.2.1 p.2.2
      simp only [eval_bind, ho, PMF.pure_bind]
      cases o with
      | none => simp only [eval_coin]; exact (rand_junk hf (hf p k hk ho)).mono (fun _ _ h => h.2) le_rfl
      | some q' =>
        refine Lift.of_forall fun a ha b hb => out (fun k' hk' hg => ?_) _ _ (mem_rand ha).2.2 ?_
        · obtain rfl := Option.some.inj (hk.symm.trans hk')
          have := congrArg PMF.support (ho.symm.trans hg)
          simp at this
        · simp at hb; simp [hb]
  · intro q s s' hs _ _ _
    refine Lift.of_forall fun a ha b hb => .inr (.inr ⟨?_, ?_, ?_⟩)
    · exact (mem_hashW_real rfl ha).1.trans (mem_hashW_real rfl hb).1.symm
    · rw [(mem_hashW ha).1, (mem_hashW hb).1, hs.1]
    · unfold Junk
      rw [(mem_hashW_real rfl ha).2, (mem_hashW_real rfl hb).2]
      exact hs.2
  · obtain ⟨h₁, h₂, -⟩ := (h.resolve_left id).resolve_left id
    exact ⟨h₁, by rw [h₂], by rw [h₂]⟩
end

end Scheme
end Sylvanite.Final
