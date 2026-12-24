import Gyre.Records.Late.Proof.StepParts
/-! # The planted hooks of the two games fit -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open Gyre.Late (nodraw_bind)
open scoped BigOperators
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q : Type} {R : Q → Type}

theorem eraseDups_map_on {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β) (l : List α)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).eraseDups = l.eraseDups.map f := by
  induction h : l.length using Nat.strong_induction_on generalizing l with | _ n ih =>
  cases l with
  | nil => rfl
  | cons a l =>
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map,
      ← ih _ (by subst h; exact Nat.lt_succ_of_le (List.length_filter_le _ _)) _ (fun x hx y hy =>
        inj x (.tail _ (List.mem_of_mem_filter hx)) y (.tail _ (List.mem_of_mem_filter hy))) rfl]
    congr 3
    refine List.filter_congr fun x hx => ?_
    by_cases e : x = a
    · simp [e]
    · have : f x ≠ f a := fun u => e (inj x (.tail _ hx) a (.head _) u)
      simp [e, this]
def Scripted (ρ : Record κ) (sid : κ.Digest) : Prop := ∃ job M o k, .datum (.list job M o k) sid ∈ ρ.log
/-- The batch and transcript of `Gyre.Reshare` for an entry of the script. -/
def entry (ρ : Record κ) (y : κ.Digest × View p × List Fq) : Sid p × View p × List Fq :=
  (sid' ρ (epsilon fun sid => ∃ c m D h u, .datum (.first sid c m D h u) y.1 ∈ ρ.log), view ρ y.1 y.2.1, y.2.2)
section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hS : Sane ν ρ) (hf : Facts F Γ H E ν ρ)
include hS
theorem scripted_batch {x : Proc κ} (hx : x ∈ ρ.procs) {sid} (hb : x.batch.map (·.1) = some sid) : Scripted ρ sid := by
  obtain ⟨M, hb⟩ := batch_of hb
  obtain ⟨o, l, -⟩ := hS.2.1.joined x hx _ M hb
  exact ⟨_, _, _, _, l⟩
theorem scripted_first {sid c m D h u head} (hd : .datum (.first sid c m D h u) head ∈ ρ.log) : Scripted ρ sid := by
  obtain ⟨x, hx, hb, -⟩ := hS.2.1.firsts _ _ _ _ _ _ _ hd
  exact scripted_batch hS hx hb
theorem scripted_line {a : Line κ} (ha : ρ.Held a) : Scripted ρ a.sid := by
  obtain ⟨k, hk, rfl⟩ := ha
  have h := (hS.2.1.disk k hk).2.2
  cases e : k.line <;> rw [e] at h
  · obtain ⟨-, x, hx, -, -, hb, -⟩ := h; exact scripted_batch hS hx hb
  · obtain ⟨-, x, hx, -, -, hb, -⟩ := h; exact scripted_batch hS hx hb
theorem entry_eq {sid c m D h u head} (hd : .datum (.first sid c m D h u) head ∈ ρ.log) (rest o) :
    entry ρ (head, rest, o) = (sid' ρ sid, view ρ head rest, o) := by
  obtain ⟨c', m', D', h', u', e⟩ := epsilon_spec (p := fun sid => ∃ c m D h u, Entry.datum (.first sid c m D h u) head ∈ ρ.log) ⟨sid, c, m, D, h, u, hd⟩
  have := hS.2.2.1 _ _ _ e hd
  simp only [Datum.first.injEq] at this
  rw [entry, this.1]
include hf
omit hS in
theorem Scripted.inj {a b : κ.Digest} (ha : Scripted ρ a) (hb : Scripted ρ b) (e : sid' ρ a = sid' ρ b) : a = b := by
  obtain ⟨_, _, _, _, ha⟩ := ha; obtain ⟨_, _, _, _, hb⟩ := hb
  exact hf.sid_inj _ _ _ _ _ _ _ _ _ _ ha hb e
theorem entry_key {sid c m D h u head} (hd : .datum (.first sid c m D h u) head ∈ ρ.log) (rest) {y} (hy : Heads ρ y.1) :
    ((entry ρ y).1 = sid' ρ sid ∧ (entry ρ y).2.1 = view ρ head rest) ↔ (y.1 = head ∧ y.2.1 = rest) := by
  obtain ⟨a, b, o⟩ := y
  obtain ⟨sid', c', m', D', h', u', hd'⟩ := hy
  rw [entry_eq hS hd']
  refine ⟨fun e => ?_, ?_⟩
  · obtain rfl := (scripted_first hS hd').inj hf (scripted_first hS hd) e.1
    exact hf.view_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd' hd e.2
  · rintro ⟨rfl, rfl⟩
    have := hS.2.2.1 _ _ _ hd' hd
    simp only [Datum.first.injEq] at this
    exact ⟨by rw [this.1], rfl⟩
theorem script_entry {sid c m D h u head} (hd : .datum (.first sid c m D h u) head ∈ ρ.log) (os) (z : Script κ) (k rest) (hz : ∀ y ∈ z, Heads ρ y.1) :
    Reshare.script Γ (sid' ρ sid) os (z.map (entry ρ)) k (view ρ head rest) = (script Γ head os z k rest).map (entry ρ) ∧
    ∀ y ∈ script Γ head os z k rest, Heads ρ y.1 := by
  have hh : Heads ρ head := ⟨_, _, _, _, _, _, hd⟩
  induction k generalizing z rest with
  | zero =>
    simp only [Reshare.script, script]
    cases os.find? (Γ.joint < ·.length) with
    | none => exact ⟨rfl, hz⟩
    | some o => exact ⟨by simp [entry_eq hS hd], List.forall_mem_cons.2 ⟨hh, hz⟩⟩
  | succ k ih =>
    have := ih ((head, rest, os.flatMap (·.getD (Γ.joint - (k + 1)) [])) :: z) (rest ++ [.shown (os.flatMap (·.getD (Γ.joint - (k + 1)) []))])
      (List.forall_mem_cons.2 ⟨hh, hz⟩)
    have sn (e : Event p) : view ρ head (rest ++ [e]) = view ρ head rest ++ [e] := by
      rw [hf.view_eq _ _ _ _ _ _ _ _ hd, hf.view_eq _ _ _ _ _ _ _ _ hd]; rfl
    rw [List.map_cons, entry_eq hS hd, sn] at this
    exact this
variable {s : State κ} {s' : Reshare.State p} {ω : Coins p} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s')
include hi hu
theorem members_at {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {sid M} (hb : x.batch = some (sid, M)) : members ρ sid x.party = some n := by
  have hm := List.mem_of_getElem? hx
  obtain ⟨o, l, -⟩ := hi.joined x hm sid M hb
  obtain ⟨n', e, y', hy', a, -⟩ := (hf.members_eq _ _ _ _ _ (log_sub hu l) x.party).2 (hi.honest n x hx).1 _ (hi.listed x hm _ hb)
  obtain ⟨y, hy, g⟩ := hu.2.1 n x hx
  rw [e, hf.hello_inj n' n y' y hy' hy (a.trans g.2.2.2.1.symm)]
theorem member_at {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {sid M} (hb : x.batch = some (sid, M)) : s.member sid x.party = some (x, n) := by
  cases e : s.member sid x.party with
  | none =>
    have := List.find?_eq_none.1 e (x, n) (List.mem_zipIdx_iff_getElem?.2 (by simpa using hx))
    simp [hb] at this
  | some y =>
    obtain ⟨a, b, c⟩ := member_idx e
    obtain ⟨M', c⟩ := batch_of c
    have := (members_at hS hf hi hu a c).symm.trans (b ▸ members_at hS hf hi hu hx hb)
    obtain ⟨w, m⟩ := y
    obtain rfl : m = n := Option.some.inj this
    exact congrArg (fun w => some (w, m)) (Option.some.inj (a.symm.trans hx))
include hr
theorem born_map : s'.born = s.born.map (sid' ρ) ∧ ∀ a ∈ s.born, Scripted ρ a := by
  have key y (hy : y ∈ s.first) : (sid' ρ y.sid).1.kind = (task' ρ y.job).kind ∧ Scripted ρ y.sid := by
    obtain ⟨x, hx, hj, -, hb, -⟩ := hi.first y hy
    obtain ⟨M, hb⟩ := batch_of hb
    obtain ⟨o, l, -⟩ := hi.joined x hx _ M hb
    exact ⟨by rw [sid'_eq hf (log_sub hu l), hj], _, _, _, _, log_sub hu l⟩
  have lis a (ha : a ∈ s.first.reverse.filterMap fun x => match x.job with | .keygen _ => some x.sid | _ => none) : Scripted ρ a := by
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 ha
    have : y.sid = a := by cases hj : y.job <;> simp [hj] at e; exact e
    exact this ▸ (key y (List.mem_reverse.1 hy)).2
  refine ⟨?_, fun a ha => lis a (List.mem_eraseDups.1 ha)⟩
  unfold Reshare.State.born State.born
  refine Eq.trans ?_ (by convert eraseDups_map_on (sid' ρ) _ fun a ha b hb => (lis a ha).inj hf (lis b hb))
  rw [hr.first, ← List.map_reverse, List.filterMap_map, List.map_filterMap]
  congr 1
  refine List.filterMap_congr fun y hy => ?_
  simp only [Function.comp, (key y (List.mem_reverse.1 hy)).1]
  cases y.job <;> rfl
theorem moved_eq {x : Proc κ} (hx : x ∈ s.procs) {sid M} (hb : x.batch = some (sid, M)) {V} (hV : x.seen = some V) (o) :
    Reshare.moved Γ H E ω s' (sid' ρ sid) (view ρ V.head V.rest) x.party o = moved Γ H E s x sid V o := by
  have hB := hS.2.2.1
  obtain ⟨-, -, -, h, u, hd, -⟩ := hi.tested x hx _ hb V hV
  have hd := log_sub hu hd
  obtain ⟨ob, lx, -⟩ := hi.joined x hx _ _ hb
  have shares {w : Proc κ} {m : ℕ} (hw : s.procs[m]? = some w) {M'} (bw : w.batch = some (sid, M')) {W} (sw : w.seen = some W) (e : W.head = V.head) :
      Reshare.sharesAt Γ H E ω s' (sid' ρ sid) (view ρ V.head V.rest) w.party = sharesAt Γ H E s V w := by
    obtain ⟨-, -, -, h', u', hd', -⟩ := hi.tested w (List.mem_of_getElem? hw) _ bw W sw
    have := hB _ _ _ (e ▸ log_sub hu hd') hd
    simp only [Datum.first.injEq] at this
    unfold Reshare.sharesAt sharesAt
    rw [← e, node_eq hf hr hu hi hB hw bw sw, this.2.2.2.1]; rfl
  have eG (a : Party p) : (a ∉ p.C ∧ ∃ n ∈ (sid' ρ sid).2 a, ∃ y ∈ s'.procs[n]?, y.members = some (sid' ρ sid).2 ∧
      y.view.head? = (view ρ V.head V.rest).head?) ↔ ∃ y ∈ s.member sid a, y.1.seen.map (·.head) = some V.head := by
    simp only [Option.mem_def, show (sid' ρ sid).2 = members ρ sid from rfl]
    constructor
    · rintro ⟨ha, n, hn, y, hy, hm, hv⟩
      rw [hr.procs, List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      obtain ⟨b, bw, e⟩ := Option.map_eq_some_iff.1 hm
      obtain ⟨ob', lw, -⟩ := hi.joined w (List.mem_of_getElem? hw) b.1 b.2 bw
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((hf.members_eq _ _ _ _ _ (log_sub hu lx) a).1.1 (by simp [hn]))
      obtain ⟨n', e', y', hy', hm', pa⟩ := (hf.members_eq _ _ _ _ _ (log_sub hu lx) a).2 ha m hm
      obtain rfl : n' = n := Option.some.inj (e'.symm.trans hn)
      obtain ⟨y, hy, gr⟩ := hu.2.1 n' w hw
      have wj : w.job = x.job := by
        obtain ⟨u, hu', -, uj, uh⟩ := (hi.lists _ _ _ _ _ lx).2.2.2.2.1 a ha m hm
        obtain ⟨n₁, h₁⟩ := List.getElem?_of_mem hu'
        obtain ⟨u', h₂, g₂⟩ := hu.2.1 n₁ u h₁
        obtain rfl := hf.hello_inj n₁ n' u' y' h₂ hy' ((g₂.2.2.2.1.trans uh).trans hm'.symm)
        rw [Option.some.inj (hw.symm.trans h₁), uj]
      obtain rfl : b.1 = sid := Scripted.inj hf ⟨_, _, _, _, log_sub hu lw⟩ ⟨_, _, _, _, log_sub hu lx⟩ (by
        rw [sid'_eq hf (log_sub hu lw), sid'_eq hf (log_sub hu lx), wj]; exact congrArg _ e)
      obtain rfl : w.party = a := gr.1.symm.trans ((congrArg (·.party) (Option.some.inj (hy.symm.trans hy'))).trans pa)
      refine ⟨(w, n'), member_at hS hf hi hu hw bw, ?_⟩
      rw [proc'_view, hf.view_eq _ _ _ _ _ _ _ _ hd] at hv
      cases sw : w.seen with
      | none => simp [sw] at hv
      | some W =>
        obtain ⟨-, -, -, h', u', hd', -⟩ := hi.tested w (List.mem_of_getElem? hw) _ bw W sw
        have hd' := log_sub hu hd'
        rw [sw, Option.elim_some, hf.view_eq _ _ _ _ _ _ _ _ hd'] at hv
        exact congrArg some (hf.view_inj _ _ _ _ _ _ _ _ _ _ _ _ _ [] [] hd' hd (by
          rw [hf.view_eq _ _ _ _ _ _ _ _ hd', hf.view_eq _ _ _ _ _ _ _ _ hd]; exact congrArg (· :: []) (Option.some.inj hv))).1
    · rintro ⟨y, hy, e⟩
      obtain ⟨a₁, rfl, a₃⟩ := member_idx hy
      obtain ⟨M', a₃⟩ := batch_of a₃
      obtain ⟨W, sw, e⟩ := Option.map_eq_some_iff.1 e
      refine ⟨(hi.honest _ _ a₁).1, y.2, members_at hS hf hi hu a₁ a₃, _, engine_at hr a₁, by simp [a₃], ?_⟩
      rw [proc'_view, sw, Option.elim_some, e, hf.view_eq _ _ _ _ _ _ _ _ hd, hf.view_eq _ _ _ _ _ _ _ _ hd]; rfl
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  have htc : (sid' ρ sid).1.com = x.job.com := by
    rw [sid'_eq hf (log_sub hu lx)]; exact (hf.list_ok _ _ _ _ _ (log_sub hu lx)).2.1
  unfold Reshare.moved moved
  dsimp only
  simp only [eG, htc]
  rw [shares hn hb hV rfl]
  congr 1; funext i a; congr 3
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨y, hy, e⟩ := (mem_filter.1 hb).2
  obtain ⟨a₁, rfl, a₃⟩ := member_idx hy
  obtain ⟨M', a₃⟩ := batch_of a₃
  obtain ⟨W, sw, e⟩ := Option.map_eq_some_iff.1 e
  rw [shares a₁ a₃ sw e, hy]; rfl
end
theorem twin_maps {α β γ : Type} {P : β → γ → Prop} {c : Prog Q R α} (hc : NoDraw c) (f : α → β) (f' : α → γ)
    (h : ∀ a, P (f a) (f' a)) : Twin P (f <$> c) (f' <$> c) := by
  induction c with
  | ret a => exact .ret (h a)
  | draw => exact hc.elim
  | ask x k ih => exact .ask fun r => ih r (hc r)
theorem nodraw_mapM {α β : Type} {f : α → Prog Q R β} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact nodraw_bind (h a) fun _ => nodraw_bind ih fun _ => trivial
theorem hooks : Hooks := by
  intro p κ F Γ G H E Q R ρ ω g N rho t attempt ha hp hS
  refine ⟨fun _ z z' => z'.2 = z.2 ∧ z'.1 = z.1.map (entry ρ) ∧ ∀ y ∈ z.1, Heads ρ y.1, ⟨rfl, rfl, by simp⟩,
    fun _ _ _ _ _ _ _ => by simp [planted], fun _ _ _ _ _ _ h => h, ?_⟩
  rintro s s' x M sid V note v ⟨z, c⟩ ⟨z', c'⟩ hi hu hr hx hb hV - - - - ⟨a₁, a₂, hz⟩
  dsimp only at a₁ a₂ hz
  subst a₁ a₂
  obtain ⟨-, -, -, h, u, hd, -⟩ := hi.tested x hx _ hb V hV
  have hd := log_sub hu hd
  have hf := facts (Γ := Γ) (H := H) (E := E) F hp G hS
  obtain ⟨ob, lx, -⟩ := hi.joined x hx _ _ hb
  have lx := log_sub hu lx
  obtain ⟨eb, lb⟩ := born_map hS hf hi hu hr
  have mv := moved_eq hS hf hi hu hr hx hb hV
  have e₁ := sid'_eq hf lx
  have at_g {l : List κ.Digest} (hl : ∀ a ∈ l, Scripted ρ a) {a} (ha : Scripted ρ a) : (l.map (sid' ρ))[g]? = some (sid' ρ a) ↔ l[g]? = some a := by
    rw [List.getElem?_map, Option.map_eq_some_iff]
    exact ⟨fun ⟨b, e, e'⟩ => (hl b (List.mem_of_getElem? e)).inj hf ha e' ▸ e, fun e => ⟨a, e, rfl⟩⟩
  have ls : Scripted ρ sid := ⟨_, _, _, _, lx⟩
  unfold planted Reshare.planted
  rw [if_neg (by simp), show (sid' ρ sid).1 = task' ρ x.job by rw [e₁]]
  cases hj : x.job with
  | keygen c =>
    refine .ret ⟨?_, rfl, rfl, hz⟩
    dsimp only
    rw [mv, eb, hf.view_eq _ _ _ _ _ _ _ _ hd]
    refine (if_congr (or_congr (not_congr ?_) ?_) rfl (congrArg _ (if_congr ?_ rfl rfl))).symm
    · exact (by rw [← List.map_singleton, ← List.map_append]; exact at_g (fun a ha => (List.mem_append.1 ha).elim (lb a) fun e => by
        rw [List.mem_singleton.1 e]; exact ls) ls)
    · rw [← List.map_take, List.mem_map]
      exact ⟨fun ⟨b, e, e'⟩ => (lb b (List.mem_of_mem_take e)).inj hf ls e' ▸ e, fun e => ⟨sid, e, rfl⟩⟩
    · cases V.rest <;> simp
  | reshare c a => exact .ret ⟨rfl, rfl, rfl, hz⟩
  | sign c a w B =>
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    obtain ⟨k, hk, -⟩ := (hi.honest n x hn).2.2.2.1 (by rw [hj]; rfl)
    obtain ⟨y, hy, gr⟩ := hu.2.1 n x hn
    obtain ⟨held, hka, -⟩ := hf.held_line y (List.mem_of_getElem? hy) k (gr.2.2.1.trans hk)
    obtain rfl : a = k.name := by rw [gr.2.1, blank_job, hj] at hka; exact Option.some.inj hka
    have e₂ := at_g lb (scripted_line hS (hf.held_root _ held))
    have e₄ : (s'.born[g]? ≠ some (nameOf ρ k.name).root.sid ∨ ¬ (nameOf ρ k.name).Fit) ↔
        (s.born[g]? ≠ x.line.map (·.root.sid) ∨ ¬ ∃ a ∈ x.line, a.Fit) := by
      rw [hf.name_eq _ held, name'_root, hf.name_sid _ (hf.held_root _ held), name'_fit, eb, Option.mem_def.1 hk]
      exact or_congr (not_congr e₂) (by simp)
    simp only [task']
    by_cases hg : s.born[g]? ≠ x.line.map (·.root.sid) ∨ ¬ ∃ a ∈ x.line, a.Fit
    · rw [if_pos hg, if_pos (e₄.2 hg)]; exact .ret ⟨rfl, rfl, rfl, hz⟩
    rw [if_neg hg, if_neg (mt e₄.1 hg)]
    have fin (z : Script κ) (hz : ∀ y ∈ z, Heads ρ y.1) :
        moved Γ H E s x sid V ((z.find? fun y => y.1 = V.head ∧ y.2.1 = V.rest).elim [] (·.2.2)) =
        Reshare.moved Γ H E ω.1 s' (sid' ρ sid) (view ρ V.head V.rest) x.party
          (((z.map (entry ρ)).find? fun y => y.1 = sid' ρ sid ∧ y.2.1 = view ρ V.head V.rest).elim [] (·.2.2)) := by
      have e : z.find? ((fun y => decide (y.1 = sid' ρ sid ∧ y.2.1 = view ρ V.head V.rest)) ∘ entry ρ) =
          z.find? fun y => y.1 = V.head ∧ y.2.1 = V.rest :=
        List.find?_congr fun y hy => decide_eq_decide.2 (entry_key hS hf hd _ (hz y hy))
      rw [mv, List.find?_map, e]
      cases z.find? _ <;> rfl
    have e₃ : (∃ o, (sid' ρ sid, view ρ V.head V.rest, o) ∈ z.map (entry ρ)) ↔ ∃ o, (V.head, V.rest, o) ∈ z := by
      refine ⟨fun ⟨o, ho⟩ => ?_, fun ⟨o, ho⟩ => ⟨o, entry_eq hS hd _ o ▸ List.mem_map_of_mem ho⟩⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.1 ho
      obtain ⟨a, b⟩ := (entry_key hS hf hd V.rest (hz y hy)).1 ⟨by rw [e], by rw [e]⟩
      exact ⟨y.2.2, a ▸ b ▸ hy⟩
    simp only [e₃]
    split
    · exact .ret ⟨fin z hz, rfl, rfl, hz⟩
    · simp only [bind_map_left, bind_pure_comp, Functor.map_map]
      refine twin_maps (nodraw_mapM ha _) _ _ fun os => ?_
      obtain ⟨a, b⟩ := script_entry hS hf hd os z Γ.joint V.rest hz
      exact ⟨a ▸ fin _ b, rfl, a, b⟩
end Gyre.Records.Late
