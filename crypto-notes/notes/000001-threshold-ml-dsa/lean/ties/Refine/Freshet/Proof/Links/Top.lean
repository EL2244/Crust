import Refine.Freshet.Proof.Links.Fails
/-! # From failed links on the code to the vault -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid MeasureTheory
open _root_.RangeKeys (leaves_serve_inv leaves_serve)
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G} {s : State Y} {grp : prepare.shape.Group}
  {g : Group} {L : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {c : Ask} {x : Local}
variable {p p' : Proc} {r : Told} {α : Type}

omit [Lock] in
theorem chain {α β γ : Type} {S : α → β → Prop} {S' : β → γ → Prop} {p : PMF α} {q : PMF β} {r : PMF γ} (c : Coupled S 1 0 p q) (c' : Coupled S' 1 0 q r) :
    Coupled (fun x z => ∃ y, S x y ∧ S' y z) 1 0 p r := fun F K h1 h => by
  simpa using three c c' (G := fun _ => 0) (K := K) h1 fun x y s => .inr fun z s' => (h x z ⟨y, s, s'⟩).trans le_add_self
/-- No guess names a secret of a link. -/
def Unnamed (s s' : State Y) (tried : List Bytes) : Prop := ∀ κ l m, ∀ e ∈ (s'.notes κ l).links m,
  ((s.notes κ l).links m = none → pair e.sid (l + 1) (m + 1) ++ e.secret ∉ s.tried) ∧ (m ∉ Y.C → ∀ x ∈ tried, x ∉ hidden Y.O e.sid (l + 1) (m + 1) e.secret)
def Secrets (s : State Y) : Prop := ∀ x ∈ s.secrets, ∃ κ l, ∃ m ∉ Y.C, ∃ e ∈ (s.notes κ l).links m, x ∈ hidden Y.O e.sid (l + 1) (m + 1) e.secret
theorem new_hidden {n : Notes Y} {x} (h : x ∈ newSecrets l n) : ∃ m ∉ Y.C, ∃ e ∈ n.links m, x ∈ hidden Y.O e.sid (l + 1) (m + 1) e.secret := by
  obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 h
  cases e : n.links m <;> rw [e] at h
  · cases h
  · exact ⟨m, of_decide_eq_true (List.mem_filter.1 hm).2, _, e, h⟩
theorem closed_tried (hj : ∀ x, p.read = .joined x → ∀ i, (s.notes κ l).links i = none) :
    let u := closed g T a s κ l c R p p' r; let u₀ := closed g T a { s with tried := [] } κ l c R p p' r
    u.1 = u₀.1 ∧ u.2 = { u₀.2 with tried := s.tried, sound := u.2.sound, found := u.2.found } ∧ (u₀.2.sound → Unnamed s u₀.2 s.tried → u.2.sound) ∧
      (Secrets s → Secrets u.2) := by
  have keep (h : Secrets s) (x) (hx : x ∈ s.secrets) : ∃ κ' j, ∃ m ∉ Y.C, ∃ e ∈ ((moved g T a s κ l c R p p' r).notes κ' j).links m,
      x ∈ hidden Y.O e.sid (j + 1) (m + 1) e.secret := by
    obtain ⟨κ', j, m, hm, e, he, b⟩ := h x hx
    refine ⟨κ', j, m, hm, e, ?_, b⟩
    by_cases d : (κ', j) = (κ, l)
    · cases d; exact (congrArg (fun n : Notes Y => n.links m) (update_at ..)).trans (after_links hj m e he)
    · exact (congrArg (fun n : Notes Y => n.links m) (update_away _ _ d)).trans he
  unfold closed; dsimp only
  split <;> try exact ⟨rfl, rfl, fun h _ => h, keep⟩
  rename_i e1 e2
  refine ⟨rfl, rfl, fun h un => ⟨h.1, h.2.1, fun y hy hx => ?_, fun j => ?_⟩, fun h x hx => (List.mem_append.1 hx).elim (fun c => ?_) (keep h x)⟩
  · obtain ⟨m, hm, e, he, b⟩ := new_hidden hy
    exact (un κ l m e ((congrArg (fun n : Notes Y => n.links m) (update_at ..)).trans he)).2 hm y hx b
  · have := (un κ l j _ ((congrArg (fun n : Notes Y => n.links j) (update_at ..)).trans (by unfold noted; rw [e1, e2]; rfl))).1 (hj _ e1 j)
    unfold noted; rwa [e1, e2]
  · obtain ⟨m, hm, e, he, b⟩ := new_hidden c
    exact ⟨κ, l, m, hm, e, (congrArg (fun n : Notes Y => n.links m) (update_at ..)).trans he, b⟩
theorem untried (hj : ∀ x, (s.hall.enter Proc.read .idle .gone κ l c).read = .joined x → ∀ i, (s.notes κ l).links i = none) :
    Coupled (fun u u₀ => u.1 = u₀.1 ∧ u.2 = { u₀.2 with tried := s.tried, sound := u.2.sound, found := u.2.found } ∧
        (u₀.2.sound → Unnamed s u₀.2 s.tried → u.2.sound) ∧ (Secrets s → Secrets u.2)) 1 0
      (Common.fixed (fun _ => ()) (host T a k (.ask κ l c) s)) (Common.fixed (fun _ => ()) (host T a k (.ask κ l c) { s with tried := [] })) := by
  rw [host, host]
  dsimp only
  split
  swap; · exact Coupled.pure ⟨rfl, rfl, fun h _ => h, id⟩
  split
  · exact Coupled.pure ⟨rfl, rfl, fun h _ => h, id⟩
  rw [Fix.bind, Fix.bind]
  refine ((Coupled.refl _).bind fun R _ e => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  subst e
  rename_i grp _ _
  rw [show oraclesFor (groupOf Y a grp) T a { s with tried := [] } = oraclesFor (groupOf Y a grp) T a s from rfl]
  generalize Nilas.Code.value _ = y
  rcases y with _ | ⟨p', r⟩
  · exact Coupled.pure ⟨rfl, rfl, fun h _ => h, id⟩
  simp only [Option.elim_some, Whole.Frame.closes_eq]
  split
  · exact Coupled.pure ⟨rfl, rfl, fun h _ => h, id⟩
  rw [Fix.map, Fix.map]
  obtain ⟨e1, e2, e3⟩ := closed_tried (g := groupOf Y a grp) (T := T) (a := a) (c := c) (R := R) (p' := p') (r := r) hj
  exact ((Coupled.refl _).mono (fun x _ e => e ▸ ⟨by rw [e1], e2, e3⟩) le_rfl le_rfl).map
theorem ask_frame : Leaves (fun u => u.2.group = s.group ∧ (∀ κ' j, (κ', j) ≠ (κ, l) → u.2.notes κ' j = s.notes κ' j) ∧ ∀ κ', ∀ j ∈ Y.C, u.2.hall.proc κ' j = s.hall.proc κ' j)
    (host T a k (.ask κ l c) s) := by
  have same : s.group = s.group ∧ (∀ κ' j, (κ', j) ≠ (κ, l) → s.notes κ' j = s.notes κ' j) ∧ ∀ κ', ∀ j ∈ Y.C, s.hall.proc κ' j = s.hall.proc κ' j :=
    ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [host]
  split
  swap; · exact same
  split
  · exact same
  rename_i run
  refine leaves_any _ fun R => ?_
  dsimp only
  generalize Nilas.Code.value _ = y
  rcases y with _ | ⟨p', r⟩
  · exact same
  rw [Option.elim_some, Whole.Frame.closes_eq]
  split
  · exact same
  refine leaves_map _ fun _ => ⟨closed_same.1, fun _ _ d => by rw [closed_same.2.2.2.1]; exact update_away _ _ d, fun κ' j hj => ?_⟩
  have d : (κ', j) ≠ (κ, l) := fun e => run (.inl ((Prod.mk.inj e).2 ▸ hj))
  rw [closed_same.2.1]
  cases c <;> try first | exact update_away _ _ d | rfl
  simp only [Hall.leave]
  split
  · split; exacts [update_away _ _ d, rfl]
  · rfl
structure Beside (a : Rho × Mat) (s : State Y) (L : List Input) (t : Kept Y) (v : Vault Y) : Prop where
  (sound : s.sound) (kept : Kept' a s L t v) (tried : s.tried = v.tried) (secrets : Secrets s) (calm : ∀ κ, ∀ j ∈ Y.C, s.hall.proc κ j = .idle)
  (listed : ∀ grp ∈ s.group, Listed (groupOf Y a grp) L t.notes)
variable (a s) in
/-- The inputs that the move shows. -/
def shownIn : Move Y → List Input
  | .ask κ l c => s.group.toList.flatMap fun grp => asked (groupOf Y a grp) (s.notes κ) κ l (s.hall.enter Proc.read .idle .gone κ l c).read c
  | _ => []
theorem shown_sub (y s') : shownIn a s y ++ L ⊆ inputs a s s' y ++ L := by
  cases y <;> try exact fun _ => id
  refine List.append_subset.2 ⟨fun x hx => List.mem_append_left _ ?_, List.subset_append_right ..⟩
  obtain ⟨grp, h1, h2⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨grp, h1, by simp [h2]⟩
theorem last_in {s' : State Y} {m'} (h : Rel T a k s' t' m') (e : s'.group = s.group) :
    (t'.hall.pool.getLast?.toList.flatMap fun e => lifeOf Y.O e.2) ⊆ inputs a s s' (.ask κ l c) ++ L := by
  rw [← h.pool, List.getLast?_map, inputs, ← e]
  cases hg : s'.group with
  | none => simp [(h.idle hg).1]
  | some grp =>
    clear hg e
    cases s'.hall.pool.getLast? <;> intro x hx <;> simp_all
theorem unnamed {s₁ s' : State Y} {L'} (K : Kept' a s₁ L' t' v') (e : s.notes = t.notes) (e' : s'.notes = t'.notes) (early : Early t t' v) (tr : s.tried = v.tried) :
    Unnamed s s' v'.tried := fun κ l m u hu => by
  obtain ⟨lv, K⟩ := K
  have H := K (s₁.group.elim (Y.group ⟨[], [], []⟩ a) (groupOf Y a)) fun _ c => by rw [Option.mem_def.1 c]; rfl
  rw [e'] at hu
  obtain ⟨y, hy, e1, e2⟩ := (H.sent κ l).1 m u hu
  exact ⟨fun c => tr ▸ early κ l m u hu (e ▸ c), fun c x hx => e1 ▸ H.unhit κ l y hy m c _ e2 x hx⟩
/-- One move on the code and on the reduction. -/
theorem real_step (y : Move Y) (h : Rel T a k s t m) (B : Beside a s L t v) :
    Coupled (fun u r => Faulty Y.O u.2.2 ∨ r.1.2.Stopped ∨ ∀ v', After a s (shownIn a s y ++ L) t v y r.1.2 v' →
        u.1 = r.1.1 ∧ Rel T a k u.2.1 r.1.2 r.2 ∧ Beside a u.2.1 u.2.2 r.1.2 v') 1 0
      (Common.fixed (fun _ => ()) (lists T a k y (s, L))) (below T a k (relay a (fun i => (k i).1) y t) m) := by
  rw [lists, Fix.map, ← PMF.map_id (below ..)]
  refine Coupled.map ?_
  dsimp only [id]
  have plain (ny : ∀ κ l c, y ≠ .ask κ l c) (tr : triedBy y = []) (same : Leaves (fun u => u.2 = { s with group := u.2.group, broke := u.2.broke } ∧
      (u.2.group = s.group ∨ s.group = none)) (host T a k y s)) : Coupled (fun u r => Faulty Y.O (inputs a s u.2 y ++ L) ∨ r.1.2.Stopped ∨
      ∀ v', After a s (shownIn a s y ++ L) t v y r.1.2 v' → u.1 = r.1.1 ∧ Rel T a k u.2 r.1.2 r.2 ∧ Beside a u.2 (inputs a s u.2 y ++ L) r.1.2 v') 1 0
      (Common.fixed (fun _ => ()) (host T a k y s)) (below T a k (relay a (fun i => (k i).1) y t) m) := by
    refine (Top.coupled_support (Top.follows y s t m h B.sound)).mono (fun u r ⟨c, hu, _⟩ => .inr ?_) le_rfl le_rfl
    obtain ⟨e, gr⟩ := Keyed.fixed_leaves _ same u hu
    rcases c with c | c | ⟨e1, c⟩
    · exact (c (e ▸ B.sound)).elim
    · exact .inl c
    refine .inr fun v' A => ⟨e1, c, e ▸ B.sound, (A.2.1 _ (shown_sub ..) fun ⟨_, _, _, d⟩ => (ny _ _ _ d).elim).imp fun lv K g d => K g ?_,
      by rw [A.2.2.1, tr, e]; exact B.tried, e ▸ B.secrets, e ▸ B.calm, fun grp d κ j => ?_⟩
    · exact gr.elim (· ▸ d) (· ▸ nofun)
    · rw [← c.notes, e]
      dsimp only
      rw [h.notes]
      rcases gr with gr | gr
      · exact ⟨List.Subset.trans (B.listed grp (gr ▸ d) κ j).1 (List.subset_append_right ..), fun x => List.Subset.trans ((B.listed grp (gr ▸ d) κ j).2 x) (List.subset_append_right ..)⟩
      · rw [(h.idle gr).2.2.2.1]; exact ⟨nofun, fun x => (x rfl).elim⟩
  cases y with
  | point z => exact plain nofun rfl ⟨rfl, .inl rfl⟩
  | parcel κ i l pc => exact plain nofun rfl ⟨rfl, .inl rfl⟩
  | enrol keys =>
    refine plain nofun rfl ?_
    rw [host]; split
    · rename_i c
      split
      exacts [⟨rfl, .inr c.1⟩, ⟨rfl, .inl rfl⟩, ⟨rfl, .inl rfl⟩]
    · exact ⟨rfl, .inl rfl⟩
  | sign i b => refine plain nofun rfl ?_; rw [host]; split; exacts [leaves_map _ fun _ => ⟨rfl, .inl rfl⟩, ⟨rfl, .inl rfl⟩]
  | guess x =>
    refine Coupled.pure (.inr (.inr fun v' A => ?_))
    have K := A.2.1 L (fun _ => id) nofun
    refine ⟨rfl, rel_marks h _ _ _ _, ⟨B.sound, fun c => ?_⟩, K, by rw [A.2.2.1, ← B.tried]; rfl, B.secrets, B.calm, B.listed⟩
    obtain ⟨κ, l, m, hm, e, he, b⟩ := B.secrets x c
    exact (unnamed (s := s) (s' := s) K h.notes h.notes A.2.2.2 B.tried κ l m e he).2 hm x (by rw [A.2.2.1]; exact List.mem_cons_self) b
  | ask κ l c =>
    have h₀ : Rel T a k { s with tried := [] } t m := rel_marks h s.secrets [] s.sound s.found
    by_cases run : ∃ grp ∈ s.group, l ∉ Y.C ∧ c.Fits
    swap
    · have e : host T a k (.ask κ l c) s = pure ((none, none), s) := by
        rw [host]; split
        · rw [if_pos (by by_contra d; exact run ⟨_, ‹_›, by tauto⟩)]
        · rfl
      have e' : relay a (fun i => (k i).1) (.ask κ l c) t = pure ((none, none), t) := by
        rw [relay]; split
        · rename_i mb hm
          obtain ⟨grp, hg, -⟩ := Option.map_eq_some_iff.1 (h.members.trans hm)
          rw [if_pos (by by_contra d; exact run ⟨_, hg, by tauto⟩)]
        · rfl
      rw [e, e']
      have sub : L ⊆ inputs a s s (.ask κ l c) ++ L := List.subset_append_right ..
      exact Coupled.pure (.inr (.inr fun v' A => ⟨rfl, h, B.sound, A.2.1 _ (shown_sub ..) fun _ => last_in h rfl, B.tried.trans A.2.2.1.symm, B.secrets, B.calm, fun grp d κ j => ⟨List.Subset.trans (B.listed grp d κ j).1 sub, fun x => List.Subset.trans ((B.listed grp d κ j).2 x) sub⟩⟩))
    obtain ⟨grp, hg, hl, hf⟩ := run
    obtain ⟨lv, K⟩ := B.kept
    have H := K _ fun _ e => by cases hg.symm.trans e; rfl
    refine (chain (Top.coupled_support (untried (h.notes ▸ (lift_ask h hg hl).2.2))) (Top.follows _ _ t m h₀ B.sound)).mono
      (fun u r ⟨u₀, ⟨⟨e1, e2, snd, sec⟩, hu, hu₀⟩, q⟩ => ?_) le_rfl le_rfl
    obtain ⟨gr, away, calm⟩ := Keyed.fixed_leaves _ ask_frame u hu
    by_cases sd : u₀.2.sound
    swap
    · by_cases gen : Genuine (groupOf Y a grp) (t.notes κ) l (t.hall.enter id .idle .gone κ l c) c
      · exact .inl (e2 ▸ fails h₀ hg hl hf H (B.listed _ hg) B.calm B.sound rfl gen hu₀ sd)
      · exact .inr (.inr fun v' A => (gen (A.1 _ _ _ rfl _ hg hl hf)).elim)
    rcases q with q | q | ⟨e3, q⟩
    · exact (q sd).elim
    · exact .inr (.inl q)
    refine .inr (.inr fun v' A => ?_)
    have c' : Rel T a k u.2 r.1.2 r.2 := e2 ▸ rel_marks q u₀.2.secrets _ _ _
    have ins : inputs a s u.2 (.ask κ l c) = asked (groupOf Y a grp) (s.notes κ) κ l (s.hall.enter Proc.read .idle .gone κ l c).read c ++
        owns (groupOf Y a grp) l (u.2.notes κ l) ++ u.2.hall.pool.getLast?.toList.flatMap fun e => lifeOf Y.O e.2.read := by
      simp only [inputs, Option.mem_def.1 hg, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have K' := A.2.1 (inputs a s u.2 (.ask κ l c) ++ L) (shown_sub ..) fun _ => last_in c' gr
    have tr : v'.tried = s.tried := A.2.2.1.trans B.tried.symm
    refine ⟨e1.trans e3, c', snd sd (tr ▸ unnamed K' h.notes q.notes A.2.2.2 B.tried), K'.imp fun lv K g d => K g (gr ▸ d), by rw [tr, e2], sec B.secrets,
      fun κ' j hj => (calm κ' j hj).trans (B.calm κ' j hj), fun grp' d κ' j => ?_⟩
    cases hg.symm.trans (gr ▸ d)
    rw [← c'.notes]
    by_cases o : (κ', j) = (κ, l)
    · cases o
      have : owns (groupOf Y a grp) l (u.2.notes κ l) ⊆ inputs a s u.2 (.ask κ l c) ++ L := by rw [ins]; intro x hx; simp [hx]
      exact ⟨List.Subset.trans (List.subset_append_left ..) this, fun _ => this⟩
    · rw [away _ _ o, h.notes]
      exact ⟨List.Subset.trans (B.listed _ hg κ' j).1 (List.subset_append_right ..), fun x => List.Subset.trans ((B.listed _ hg κ' j).2 x) (List.subset_append_right ..)⟩

/-! ## The whole run -/
theorem broken_stays (p : Above Y α) (b : v.Broken) : ∀ w ∈ (above T a k p m v).support, w.2.Broken := by
  refine Keyed.fixed_leaves T (leaves_serve_inv (I := Vault.Broken) (fun x v b => ?_) _ b)
  have up {v' : Vault Y} (h : (v.twin → v'.twin) ∧ (v.forged → v'.forged) ∧ (v.failed → v'.failed) ∧ (v.named → v'.named) ∧ (v.faked → v'.faked)) : v'.Broken :=
    b.imp h.1 (Or.imp h.2.1 (Or.imp h.2.2.1 (Or.imp h.2.2.2.1 h.2.2.2.2)))
  rcases x with z | x
  · exact leaves_map _ fun _ => b
  cases x <;> rw [opened, vault]
  · exact leaves_map _ fun _ => up ⟨.inl, id, id, id, id⟩
  · exact leaves_map _ fun _ => b
  · exact up ⟨id, .inl, id, id, id⟩
  · split; exacts [b, leaves_map _ fun _ => b]
  · split; exacts [b, leaves_map _ fun _ => up ⟨id, id, .inl, .inl, id⟩]
  · cases v.key _ <;> exact b
  · exact up ⟨id, id, id, id, .inl⟩
  · exact up ⟨id, id, id, .inl, id⟩
theorem stops_run (p : Prog (Move Y) Move.Reply α) (h : t.Stopped) (m) : ∀ r ∈ (below T a k (p.serve (relay a fun i => (k i).1) t) m).support, r.1.2.Stopped := by
  induction p using Prog.induction_do generalizing t m with
  | hp v => intro r hr; rw [serve_pure, below_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | hs β l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b h m r hb
  | hc y f ih =>
    intro r hr
    rw [serve_seq, serve_call, below_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ih _ (stays T a k y h m b hb) _ r hr
theorem run_le (p : Prog (Move Y) Move.Reply α) (h : Rel T a k s t m) (B : Beside a s L t v) :
    mean (Common.fixed (fun _ => ()) (p.serve (lists T a k) (s, L))) (fun r => ind (¬ r.2.1.sound ∧ ¬ Faulty Y.O r.2.2)) ≤
      mean (below T a k (p.serve (relay a fun i => (k i).1) t) m) (fun r => ind r.1.2.Stopped) +
        mean (above T a k (p.serve (masked a fun i => (k i).1) (strip t)) m v) fun w => ind w.2.Broken := by
  have zero (p : Prog (Move Y) Move.Reply α) (u : State Y × List Input) (b : Faulty Y.O u.2) :
      mean (Common.fixed (fun _ => ()) (p.serve (lists T a k) u)) (fun r => ind (¬ r.2.1.sound ∧ ¬ Faulty Y.O r.2.2)) = 0 :=
    (mean_ind_eq_zero ..).2 fun r hr c => c.2 (Keyed.fixed_leaves _ (leaves_serve_inv (I := fun u : State Y × List Input => Faulty Y.O u.2)
      (fun _ _ b => leaves_map _ fun _ => b.mono (List.subset_append_right ..)) p b) r hr)
  induction p using Prog.induction_do generalizing s t m L v with
  | hp x => exact (mean_pure ..).le.trans ((ind_neg fun c => c.1 B.sound).le.trans zero_le)
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, Fix.bind, below_bind, above_bind, Fix.map, Fix.sample, below_map, above_map, below_sample, above_sample, mean_bind, mean_map, ← mean_add]
    exact mean_mono _ fun b _ => ih b h B
  | hc y f ih =>
    simp only [serve_seq, serve_call, Fix.bind, below_bind, above_bind, mean_bind]
    by_cases nf : Faulty Y.O (shownIn a s y ++ L)
    · refine (mean_le _ fun u hu => (zero _ _ ?_).le).trans zero_le
      rw [lists, Fix.map, PMF.mem_support_map_iff] at hu
      obtain ⟨u, -, rfl⟩ := hu
      exact nf.mono (shown_sub ..)
    have sub : L ⊆ shownIn a s y ++ L := List.subset_append_right ..
    refine three (real_step y h B) (both h (B.kept.imp fun lv K g c => (K g c).mono sub) nf (fun grp d κ j =>
      ⟨List.Subset.trans (B.listed grp d κ j).1 sub, fun x => List.Subset.trans ((B.listed grp d κ j).2 x) sub⟩) ?_) (fun _ => mean_ind_le_one ..) fun u r c => ?_
    · rintro κ l c rfl hl grp hg
      rw [(lift_ask h hg hl).1, ← h.notes]
      exact fun x hx => List.mem_append_left _ (List.mem_flatMap.2 ⟨grp, by simpa using hg, hx⟩)
    have stop (c : r.1.2.Stopped) := (mean_ind_le_one (Common.fixed (fun _ => ()) ((f u.1).serve (lists T a k) u.2)) fun r => ¬ r.2.1.sound ∧ ¬ Faulty Y.O r.2.2).trans
      (le_mean _ fun x hx => (ind_pos (stops_run (T := T) (a := a) (k := k) (f r.1.1) c r.2 x hx)).ge)
    rcases c with c | c | c
    · exact .inl ((zero _ _ c).le.trans zero_le)
    · exact .inl (stop c)
    refine .inr fun w d => ?_
    rcases d with d | d | ⟨e, A⟩
    · exact (mean_ind_le_one ..).trans (le_add_left (le_mean _ fun x hx => (ind_pos (broken_stays _ d x hx)).ge))
    · exact (stop d).trans le_self_add
    · obtain ⟨e1, c1, c2⟩ := c _ A
      rw [e, ← e1]
      exact ih u.1 c1 c2
theorem holds_start (g lv) : Holds g [] lv (.start : Kept Y) .start :=
  ⟨by simp [Vault.Broken, Vault.start], nofun, fun _ _ _ _ _ _ => by simp [Kept.start], nofun, nofun, fun _ _ c => (c rfl).elim, fun _ _ => ⟨trivial, fun c => (c rfl).elim⟩,
    fun _ _ => rfl, fun _ _ => ⟨nofun, nofun⟩, nofun, nofun, nofun, nofun, nofun⟩
omit [Lock] in
theorem closed_pr (p : Play Prop) : ENNReal.ofReal (Env.closed.Pr p) = mean (Common.fixed (fun _ => ()) p) ind := by
  rw [Env.Pr, Env.closed, Env.law_fixed, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), mean_ind_true]
theorem found_le (T : Y.Table) (A : Adversary Y) : mean (Common.fixed (fun _ => ()) (listed T A)) (fun L => ind (Faulty Y.O L)) ≤ .ofReal (clash T A + zero T A) := by
  rw [clash, collision, zero, ENNReal.ofReal_add (Env.pr_nonneg _ _) (Env.pr_nonneg _ _), closed_pr, closed_pr]
  simp only [toClash, toZero, Fix.bind, Fix.map, Fix.pure, mean_bind, mean_map, mean_pure, ← mean_add]
  refine mean_mono _ fun L _ => (ind_or_le ..).trans (add_le_add (ind_mono fun ⟨e, a, e', b, c⟩ => ?_) (ind_mono fun ⟨e, a, c⟩ => ?_))
  · cases f : (L ×ˢ L).find? fun e => e.1 ≠ e.2 ∧ dig Y.O e.1 = dig Y.O e.2 with
    | none => exact absurd (List.find?_eq_none.1 f (e, e') (List.mem_product.2 ⟨a, b⟩)) (by simpa using c)
    | some y => simpa using List.find?_some f
  · cases f : L.find? (dig Y.O · = zeros 64) with
    | none => exact absurd (List.find?_eq_none.1 f e a) (by simpa using c)
    | some y => simpa using List.find?_some f
theorem failed_le (ok : Y.Ok) (T : Y.Table) (E) (A : Adversary Y) : Common.fixed (fun _ => ()) ((¬ ·.2) <$> game T A) True ≤ .ofReal (clash T A + zero T A) +
    (Common.fixed T ((fun e => e.t.Stopped) <$> played E A) True + Common.fixed T ((·.2.Broken) <$> (toVault A).serve opened .start) True) := by
  refine le_trans ?_ (add_le_add (found_le T A) le_rfl)
  have tv : (toVault A).serve opened .start = sample (unif (Rho × Mat)) >>= fun a => (each Y.s.n fun _ => sample Y.keygen) >>= fun k =>
      (fun r => ((), r.2)) <$> (((A (a, fun j => (k j).1)).serve (masked a fun j => (k j).1) .start).serve (lower a k) .empty).serve opened .start := by
    simp only [toVault, serve_seq, serve_sample, Model.serve_draws, bind_map_left]
    exact congrArg _ (funext fun a => congrArg _ (funext fun k => serve_map ..))
  simp only [← mean_ind_true, tv, game, played, listed, Fix.bind, Fix.map, Fix.sample, Fix.pure, Fix.each,
    mean_bind, mean_map, mean_pure, ← mean_add]
  clear tv
  apply mean_mono
  intro a _
  apply mean_mono
  intro k _
  have run := run_le (T := T) (L := []) (v := .start) (A (a, fun i => (k i).1)) (Top.rel_start (a := a) (k := k) ok)
    ⟨trivial, ⟨fun _ => [], fun g _ => holds_start g _⟩, rfl, nofun, fun _ _ _ => rfl, nofun⟩
  rw [← serve_abs (h := lists T a k) Prod.fst (fun _ _ => by rw [lists, Functor.map_map]; exact id_map _) _ (.start, []), Fix.map, mean_map]
  refine le_trans (mean_mono _ (g' := fun r => ind (Faulty Y.O r.2.2) + ind (¬ r.2.1.sound ∧ ¬ Faulty Y.O r.2.2)) fun r _ =>
    (ind_mono fun c => (Classical.em _).imp_right fun d => ⟨c, d⟩).trans (ind_or_le ..)) ?_
  rw [mean_add]
  refine add_le_add le_rfl (run.trans (add_le_add ?_ ?_))
  · change _ ≤ mean (below T a k (finish a _ E A) .empty) _
    rw [Win.finish_eq, below_bind, mean_bind]
    refine mean_mono _ fun r _ => ?_
    by_cases c : r.1.2.Stopped
    · exact (ind_le_one _).trans (le_mean _ fun x hx => (ind_pos (Win.closing_stopped c x hx)).ge)
    · exact (ind_neg c).le.trans zero_le
  · exact le_rfl
omit [Lock] in
theorem vaulted : Vaulted := by
  intro _ Y E A q n u ok hc
  let _ : ∀ z : Point Y.G, MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Point Y.G, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have m (p : Dealing.O Y.G Prop) : Measurable fun T : Y.Table => Common.fixed T p True := by
    simp only [← mean_ind_true]; exact measurable_fixed p ind
  refine (lintegral_mono fun T => failed_le ok T E A).trans ?_
  rw [lintegral_add_right _ ((m _).fun_add (m _)), lintegral_add_left (m _)]
  have e (i) : 0 ≤ Y.scheme.euf World.rom.env (toForger E A i) := Env.pr_nonneg _ _
  have s := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => e i
  refine add_le_add le_rfl ?_
  rw [ENNReal.ofReal_add (by unfold loss; positivity) (by exact Env.pr_nonneg _ _), loss, ENNReal.ofReal_add s (by positivity)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (add_le_add (forged_le E A) ((met_le ok E hc).trans_eq ?_))
    · change whole _ ≤ _
      simp only [Keyed.whole_map, ← mean_add]
      exact mean_mono _ fun _ _ => ind_or_le ..
    · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  · change whole _ ≤ _
    rw [whole_eq_lazy, breaks, Env.Pr, Env.law_random, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

end Refine.Freshet.Whole.Links
