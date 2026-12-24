import KeyMoves.Bytes.Proof.HopsGames

/-! # Forged signatures: the strict test is the plain one until the first forgery, and the forger wins with it -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (eachOf Nil)
open GyreHelped.Links.Kem (Ask)
variable {T : Sorts} {F : Frame T} {α τ : Type} {P : Public} {strict : Bool} {opens : F.Slot → Option F.suite.Coins}

theorem answers_found {kem sign} {c : Call F} {u : Sigs × Tbl F × τ} {r} (h : r ∈ (answers P strict opens kem sign c u).support) :
    ∃ l, r.2.1.2 = u.1.2 ++ l := by
  cases c <;> simp only [answers, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h
  case opens => exact ⟨[], by simp [h]⟩
  case check => exact ⟨_, by rw [h]⟩
  all_goals obtain ⟨_, -, rfl⟩ := h; exact ⟨[], by simp⟩
theorem mem_forged {s : Sigs} {vk d σ y} : y ∈ forged F P s vk d σ ↔
    y.1 < F.n ∧ F.suite.verify vk (F.suite.message d) σ = true ∧ P.vk y.1 = vk ∧ (y.1, d) ∉ s.1 ∧ y.2 = (d, σ) := by
  simp only [forged, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨_, a, e⟩ => e ▸ ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, rfl⟩, fun ⟨a, b, c, d, e⟩ => ⟨y.1, ⟨a, b, c, d⟩, by rw [← e]⟩⟩
/-- A forgery under the key of `p` was found. -/
def Found (p : ℕ) (s : Sigs) : Prop := ∃ y ∈ s.2, y.1 = p

variable (keys : Keys F) (coins : F.Slot → F.suite.Coins) (links : Links F) (opens)
theorem strict_hop (code : Public → Prog (Call F) Call.Ans Prop) : game keys coins links false opens code ≤ game keys coins links true opens code +
    ∑ p : Fin F.n, mean (lawWith (plain keys coins links false opens) (code (pub keys links)) (start F)) fun r => ind (Found p r.2.1) := by
  have run := until_run (h := plain keys coins links false opens) (h' := plain keys coins links true opens) (Rel := Eq)
    (Lost := fun u => ∃ p ∈ (univ : Finset (Fin F.n)), Found p u.1) (Won := fun _ => False)
    (fun c u ⟨p, m, y, a, b⟩ r hr => let ⟨_, e⟩ := answers_found hr; ⟨p, m, y, e ▸ List.mem_append_left _ a, b⟩) (fun _ _ => False.elim)
    (fun c u _ e => by
      subst e
      cases c
      case check vk d σ =>
        refine .pure ?_
        rcases e : forged F (pub keys links) u.1 vk d σ with _ | ⟨y, l⟩
        · exact .inl ⟨by simp, rfl⟩
        · exact .inr (.inl ⟨⟨y.1, (mem_forged.1 (e ▸ List.mem_cons_self)).1⟩, mem_univ _, y, by simp, rfl⟩)
      all_goals exact (Coupled.refl _).mono (fun _ _ e => .inl ⟨e ▸ rfl, e ▸ rfl⟩) le_rfl le_rfl) (code (pub keys links)) (rfl : start F = _)
  have := run (fun r => ind (r.1 ∧ ¬ ∃ p ∈ (univ : Finset (Fin F.n)), Found p r.2.1)) (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' e => by
    rcases e with e | e | e
    exacts [ind_mono fun h => e.1 ▸ h.1, ind_mono fun h => (h.2 e).elim, e.elim]
  rw [one_mul, add_zero] at this
  refine le_trans ?_ (add_le_add this (mean_ind_exists_le ..))
  exact (mean_ind_mono _ fun r _ h => by tauto).trans (mean_ind_or_le ..)

abbrev Log := List (Common.Bytes × Option ℕ)
/-- The signers of the forger's game, with the log of the signer under attack. -/
def signsFor (p : ℕ) (found : List (Place × ℕ × ℕ)) (q d : ℕ) (t : Log × Unit) : PMF (ℕ × Log × Unit) :=
  if ∃ y ∈ found, y.1 = p then .pure (0, t) else (signOf links q d).map fun σ => (σ, if q = p then (F.suite.message d, some σ) :: t.1 else t.1, ())
/-- The first forgery under the key of `p` is valid, and its message was not sent to the signer. -/
def Wins (F : Frame T) (p vk : ℕ) (s : Sigs) (log : Log) : Prop := ∃ y ∈ s.2.find? (·.1 = p),
  F.suite.verify vk (F.suite.message y.2.1) y.2.2 = true ∧ F.suite.message y.2.1 ∉ log.map Prod.fst
theorem forge_hop (p : ℕ) (code : Prog (Call F) Call.Ans α) :
    mean (lawWith (plain keys coins links false opens) code (start F)) (fun r => ind (Found p r.2.1)) ≤
    mean (lawWith (answers (pub keys links) false opens (fun a t => .pure (kemOf keys coins a, t)) (signsFor links p)) code (([], []), fun _ => none, [], ()))
      fun r => ind (Wins F p ((pub keys links).vk p) r.2.1 r.2.2.2.1) := by
  have run := until_run (h := plain keys coins links false opens)
    (h' := answers (pub keys links) false opens (fun a t => .pure (kemOf keys coins a, t)) (signsFor links p))
    (Rel := fun u u' => u.1 = u'.1 ∧ u.2.1 = u'.2.1 ∧ ¬ Found p u.1 ∧ ∀ d, F.suite.message d ∈ u'.2.2.1.map Prod.fst → (p, d) ∈ u.1.1)
    (Lost := fun _ => False) (Won := fun u => Wins F p ((pub keys links).vk p) u.1 u.2.2.1) (fun _ _ => False.elim)
    (fun c u ⟨y, a, b⟩ r hr => by
      have has : ∃ y ∈ u.1.2, y.1 = p := ⟨y, List.mem_of_find?_eq_some a, by simpa using List.find?_some a⟩
      obtain ⟨l, e⟩ := answers_found hr
      refine ⟨y, by rw [e, List.find?_append, a]; rfl, ?_⟩
      cases c <;> simp only [answers, signsFor, if_pos has, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, exists_eq_left] at hr
      case opens | check => exact hr ▸ b
      case kem | sign => exact hr ▸ b
      all_goals obtain ⟨_, -, rfl⟩ := hr; exact b)
    (by
      rintro c ⟨s, tb, ⟨⟩⟩ ⟨_, _, log, ⟨⟩⟩ ⟨rfl, rfl, a, b⟩
      cases c
      case check vk d σ =>
        refine .pure ?_
        by_cases e : ∃ y ∈ forged F (pub keys links) s vk d σ, y.1 = p
        · refine .inr (.inr ?_)
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y : Place × ℕ × ℕ => decide (y.1 = p))).2 (by simpa using e))
          obtain ⟨-, v, k, n, f⟩ := mem_forged.1 (List.mem_of_find?_eq_some hy)
          obtain rfl : y.1 = p := by simpa using List.find?_some hy
          refine ⟨y, ?_, by rw [f, k]; exact v, by rw [f]; exact fun m => n (b _ m)⟩
          rw [List.find?_append, List.find?_eq_none.2 fun z hz h => a ⟨z, hz, by simpa using h⟩]; exact hy
        · exact .inl ⟨rfl, rfl, rfl, fun ⟨y, m, h⟩ => (List.mem_append.1 m).elim (fun m => a ⟨y, m, h⟩) fun m => e ⟨y, m, h⟩, b⟩
      case sign q d =>
        simp only [plain, answers, signsFor, if_neg (show ¬ ∃ y ∈ s.2, y.1 = p from a), PMF.map_comp]
        refine coupled_maps _ fun σ _ => .inl ⟨rfl, rfl, rfl, a, fun d' m => ?_⟩
        by_cases e : q = p <;> simp only [Function.comp, e, if_true, if_false, List.map_cons, List.mem_cons, EmbeddingLike.apply_eq_iff_eq] at m ⊢
        exacts [m.imp (congrArg _) (b _), .inr (b _ m)]
      case kem => simp only [plain, answers, PMF.pure_map]; exact .pure (.inl ⟨rfl, rfl, rfl, a, b⟩)
      case opens => exact .pure (.inl ⟨rfl, rfl, rfl, a, b⟩)
      all_goals exact coupled_maps _ fun _ _ => .inl ⟨rfl, rfl, rfl, a, b⟩)
    code (s := start F) (t := (([], []), fun _ => none, [], ())) ⟨rfl, rfl, by simp [Found, start], by simp⟩
  simpa using run (fun r => ind (Found p r.2.1)) (fun r => ind (Wins F p ((pub keys links).vk p) r.2.1 r.2.2.2.1)) (fun _ => ind_le_one _) fun r r' e => by
    rcases e with e | e | e
    exacts [ind_mono fun h => (e.2.2.2.1 h).elim, e.elim, ind_mono fun _ => e]

def signer (sk : F.suite.SK) : (x : Empty ⊕ Common.Bytes) → Log → Prog Empty Nil (Two Nil (fun _ => Option ℕ) x × Log) := F.suite.scheme.oracle sk
theorem signer_call (sk : F.suite.SK) (m : Common.Bytes) (t : Log × Unit) :
    under nothing (signer sk) (.inr m) t = (F.suite.sign sk m).map fun σ => (some σ, (m, some σ) :: t.1, ()) := by
  show (lawWith nothing ((fun s : Option ℕ => (s, (m, s) :: t.1)) <$> some <$> sample (F.suite.sign sk m)) t.2).map _ = _
  simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
variable (code : Public → Prog (Call F) Call.Ans Prop)
/-- The forger, with its types written out. -/
def forgerOf (p : Fin F.n) (vk : ℕ) : Prog (Empty ⊕ Common.Bytes) (Two Nil fun _ => Option ℕ) (Common.Bytes × ℕ) := do
  let keys ← sample (eachOf fun _ : Fin F.n => F.suite.keygen); let coins ← sample (unif (F.Slot → F.suite.Coins))
  let links ← sample (eachOf fun _ : Fin F.n => F.suite.linkgen)
  let P : Public := ⟨spread F fun q => (keys q).1, spread F (update (fun q => (links q).1) p vk)⟩
  let s ← aside (Table.law F) ((code P).serve (serve P false (some <| coins ·) (trueKem keys coins) fun found q d =>
    if ∃ y ∈ found, y.1 = p.val then pure 0 else if q = p.val then (·.getD 0) <$> call (R := Two Nil fun _ => Option ℕ) (.inr (F.suite.message d))
    else if h : q < F.n then sample (F.suite.sign (links ⟨q, h⟩).2 (F.suite.message d)) else pure 0) ([], []))
  pure (((s.2.2.find? (·.1 = p.val)).map fun y => (F.suite.message y.2.1, y.2.2)).getD ([], 0))
theorem euf_eq (p : Fin F.n) : F.suite.scheme.euf Env.closed (forger code p) = Env.closed.Pr (sample F.suite.linkgen >>= fun k =>
    (fun x => F.suite.verify k.1 x.1.1 x.1.2 = true ∧ x.1.1 ∉ x.2.map Prod.fst) <$>
      (forgerOf code p k.1).serve (signer k.2) []) := rfl
theorem found_le (p : Fin F.n) : averaged F (fun keys coins links => mean (lawWith (plain keys coins links false (some <| coins ·))
    (code (pub keys links)) (start F)) fun r => ind (Found p r.2.1)) ≤ .ofReal (F.suite.scheme.euf Env.closed (forger code p)) := by
  rw [euf_eq, Env.ofReal_pr, closed_law]
  simp only [averaged, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_serve, forgerOf, mean_lawWith_sample, mean_aside, mean_lawWith_pure]
  rw [mean_comm F.suite.linkgen]; refine mean_mono _ fun keys _ => ?_
  rw [mean_comm F.suite.linkgen]; refine mean_mono _ fun coins _ => ?_
  refine (GyreHelped.Links.mean_eachOf_update _ p _).trans_le (mean_mono _ fun k _ => mean_mono _ fun links _ => (forge_hop _ keys coins _ p _).trans ?_)
  generalize e : @update _ _ (fun a b => propDecidable (a = b)) links p k = links'
  have at_p : links' p = k := by rw [← e]; simp
  have other (q) (h : q ≠ p) : links' q = links q := by rw [← e]; simp [h]
  have P : pub keys links' = ⟨spread F fun q => (keys q).1, spread F (update (fun q => (links q).1) p k.1)⟩ := by
    unfold pub; congr 2; funext q
    by_cases h : q = p
    · rw [h, at_p, update_self]
    · rw [other q h, update_of_ne h]
  rw [← P]
  refine le_of_eq_of_le (congrArg₂ _ ?_ rfl) (mean_mono _ fun r _ => ind_mono ?_)
  · congr 2
    · funext a t; rw [trueKem_eq]; rfl
    · funext found q d t
      unfold signsFor signOf
      split
      · rfl
      by_cases h : q = p
      · subst h
        simp only [if_true, dif_pos p.2, Fin.eta, lawWith_map, lawWith_call, signer_call, PMF.map_comp, at_p]; rfl
      simp only [if_neg h]
      split
      · rw [other _ fun e => h (congrArg Fin.val e)]; rfl
      · rw [PMF.pure_map]; rfl
  · rintro ⟨y, a, b⟩
    rw [Option.mem_def.1 a]
    rwa [show (pub keys links').vk p = k.1 by simp [pub, spread, at_p]] at b

end KeyMoves.Bytes
