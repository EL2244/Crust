import Sylvanite.Proof.Math.Final.FocusOmu
import Sylvanite.Proof.Math.Final.PwReal
import Sylvanite.Proof.Math.Final.SlimQ
/-! Password guessing with all stolen outputs under one key: the other keys may be corrupt. -/
open ENNReal
namespace Sylvanite

theorem Comp.Cost.unmap {Q α β : Type} {R : Q → Type} {w : Q → ℕ} {f : α → β} {c : Comp Q R α} {n}
    (h : (f <$> c).Cost w n) : c.Cost w n := by
  induction c generalizing n with
  | pure a => exact .pure ..
  | query q k ih => cases h with | query _ _ _ h => exact .query _ _ _ fun r => ih r (h r)
  | sample p k ih => cases h with | sample _ _ _ h => exact .sample _ _ _ fun r => ih r (h r)

namespace Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {S : Scheme Q R Leak}
  (X : S.ClientSim) {u n : ℕ} {B : M.Adv Pw (Pw.Ans Leak) Bytes}

abbrev Srvs (S : Scheme Q R Leak) := ∀ q : Srv, S.fresh.Servers → Comp Q R (q.Ans Leak × S.fresh.Servers)

/-- The victim and the servers `h`. -/
noncomputable def vicC (h : S.Srvs) : ∀ q : Pw, X.mute.Victim × S.fresh.Servers →
    Comp Q R (q.Ans Leak × (X.mute.Victim × S.fresh.Servers))
  | .srv q, s => (fun o => (o.1, { s.1 with book := o.2.1 }, o.2.2)) <$>
      S.fresh.bookIf h true q (s.1.book, s.2)
  | .enrol D, s => if s.1.pw.isSome then pure ((), s) else
      (fun x => ((), { s.1 with pw := some (x, D) }, s.2)) <$> coin D
  | .steal i t, s => s.1.pw.elim (pure (([], none), s)) fun x =>
      (fun o => (o.1, { s.1 with book := o.2.1, stolen := s.1.stolen.insert (i, t) }, o.2.2)) <$>
        S.fresh.bookIf h false (.value i t x.1) (s.1.book, s.2)
  | .watch i t, s => s.1.pw.elim (pure (([], none, none, none), s)) fun x =>
      (fun o => (o.1, { s.1 with book := o.2.1 }, o.2.2)) <$>
        S.fresh.bookIf h true (.session i t (List.replicate S.nOut x.1) false) (s.1.book, s.2)
  | .start i t, s => s.1.pw.elim (pure (([], none), s)) fun x =>
      (fun o => (o.1, { s.1 with book := o.2.1 }, o.2.2)) <$>
        S.fresh.bookIf h true (.start i t (List.replicate S.nOut x.1)) (s.1.book, s.2)
  | .cli q, s => (fun r => (r.1, { s.1 with clients := r.2 }, s.2)) <$>
      X.mute.pwClient (List.replicate (s.1.pw.elim 0 (·.1.length)) 0) q s.1.clients

theorem serve_blank (h : S.Srvs) {α} (A : M.Adv Pw (Pw.Ans Leak) α) (v s) :
    serve h (wrap (blankVictim X) A v) s =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (vicC X h) A (v, s) := by
  refine serve_wrap_of _ _ _ ?_ ..
  have e : X.mute.note = S.fresh.note := by funext b q r; cases q <;> rfl
  rintro q ⟨⟨pw, b, st, cl⟩, s⟩
  cases q <;> cases pw <;> simp only [blankVictim, victim, vicC, noted, bookIf, e, Option.elim,
    serve_map, serve_alone, hon_map, Functor.map_map, if_true] <;>
    first | rfl | (erw [serve_call]; try rfl)

/-- The same behind `focusStep`. -/
noncomputable def focC (u : ℕ) (made : List (Given Leak)) (secs : List (ℕ × Option Bytes)) :
    ∀ q : Pw, Focus × X.mute.Victim × S.fresh.Servers →
      Comp Q R (q.Ans Leak × (Focus × X.mute.Victim × S.fresh.Servers))
  | .srv q, s => (fun o => (o.1, o.2.1, { s.2.1 with book := o.2.2.1 }, o.2.2.2)) <$>
      S.fresh.focusC u made secs true q (s.1, s.2.1.book, s.2.2)
  | .steal i t, s => s.2.1.pw.elim (pure (([], none), s)) fun x =>
      (fun o => (o.1, o.2.1, { s.2.1 with
        book := o.2.2.1
        stolen := if s.1.live.getD i false then s.2.1.stolen.insert (i, t) else s.2.1.stolen },
        o.2.2.2)) <$> S.fresh.focusC u made secs false (.value i t x.1) (s.1, s.2.1.book, s.2.2)
  | .watch i t, s => s.2.1.pw.elim (pure (([], none, none, none), s)) fun x =>
      (fun o => (o.1, o.2.1, { s.2.1 with book := o.2.2.1 }, o.2.2.2)) <$> S.fresh.focusC u made secs
        true (.session i t (List.replicate S.nOut x.1) false) (s.1, s.2.1.book, s.2.2)
  | .start i t, s => s.2.1.pw.elim (pure (([], none), s)) fun x =>
      (fun o => (o.1, o.2.1, { s.2.1 with book := o.2.2.1 }, o.2.2.2)) <$> S.fresh.focusC u made secs
        true (.start i t (List.replicate S.nOut x.1)) (s.1, s.2.1.book, s.2.2)
  | q, s => (fun o => (o.1, s.1, o.2)) <$> vicC X S.fresh.servers q s.2

theorem serve_focusStep (made secs q) (s : Focus × X.mute.Victim × S.fresh.Servers) :
    (fun o => (o.1.1, o.1.2, o.2)) <$> serve (M := M) (vicC X S.fresh.servers)
      (focusStep u made secs q s.1) s.2 = hon (focC X u made secs q s) := by
  have c : ∀ q s, serve (M := M) (vicC X S.fresh.servers) (pwCall q) s =
      hon (vicC X S.fresh.servers q s) := fun q s => serve_call ..
  obtain ⟨st, ⟨pw, b, sl, cl⟩, s⟩ := s
  rcases q with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> cases pw <;>
    simp only [focusStep, focusSrv, focC, focusC, Focus.on, onC, Option.elim] <;> (try split_ifs) <;>
    first | rfl | (simp only [serve_map, c, vicC, Option.elim, hon_map, Functor.map_map]; try rfl)

structure PRel (u n : ℕ) (ks : List S.Minted) (s : X.mute.Victim × S.fresh.Servers)
    (s' : Focus × X.mute.Victim × S.fresh.Servers) : Prop where
  srv : S.fresh.FRel u n ks (s.1.book, s.2) (s'.1, s'.2.1.book, s'.2.2)
  pw : s.1.pw = s'.2.1.pw
  clients : s.1.clients = s'.2.1.clients
  stolen : ∀ k ∈ s'.2.1.stolen, k ∈ s.1.stolen ∧ k.1 < s.1.book.keys
  nodup : s'.2.1.stolen.Nodup

variable {H : ∀ q, R q}

/-- Only keys that exist are corrupt. -/
def Sane (b : Book) : Prop := ∀ c ∈ b.corrupt, c < b.keys

theorem bookIf_book {h : S.Srvs} {nb q s o} (ho : o ∈ ((S.fresh.bookIf h nb q s).eval H).support) :
    s.1.keys ≤ o.2.1.keys ∧ o.2.1.keys ≤ s.1.keys + q.wKey ∧ (FBad u n s.1 → FBad u n o.2.1) ∧
      (Sane s.1 → Sane o.2.1) := by
  simp only [bookIf, eval_map, PMF.mem_support_map_iff] at ho
  obtain ⟨o, -, rfl⟩ := ho
  cases nb
  · exact ⟨le_rfl, Nat.le_add_right .., id, id⟩
  refine ⟨?_, note_keys .., fun b => b.note .., fun b => ?_⟩
  · cases q <;> simp only [note, Book.answer, if_true] <;> (try split_ifs) <;> simp
  cases q <;> simp only [note, Book.answer, if_true] <;> (try split_ifs) <;> try exact b
  · exact fun c hc => Nat.lt_succ_of_lt (b c hc)
  · exact fun c hc => (List.mem_cons.1 hc).elim (fun e => by subst e; assumption) (b c)

theorem vicC_book {h : S.Srvs} {q s o} (ho : o ∈ ((vicC X h q s).eval H).support) :
    o.2.1.book.keys ≤ s.1.book.keys + Pw.srvW Srv.wKey q ∧
      (FBad u n s.1.book → FBad u n o.2.1.book) ∧ (Sane s.1.book → Sane o.2.1.book) := by
  obtain ⟨⟨pw, b, st, cl⟩, s⟩ := s
  cases q <;> cases pw <;> simp only [vicC, Option.elim, Option.isSome, Bool.false_eq_true, if_true,
    if_false, eval_map, PMF.mem_support_map_iff, pure_def, eval_pure,
    PMF.mem_support_pure_iff] at ho <;>
    first
      | (subst ho; exact ⟨Nat.le_add_right .., id, id⟩)
      | (obtain ⟨o, ho, rfl⟩ := ho
         first | exact (bookIf_book ho).2 | exact ⟨Nat.le_add_right .., id, id⟩)

theorem focC_step {ks : List S.Minted} (hu : ks.length = u) (q s s') (h : PRel X u n ks s s')
    (hb : ¬ FBad u n s.1.book) :
    Lift (fun o o' => FBad u n o.2.1.book ∨ (o.1 = o'.1 ∧ PRel X u n ks o.2 o'.2)) 0
      ((vicC X (S.fresh.preset (ks[·]?)) q s).eval H)
      ((focC X u (ks.map S.given) (S.secsOf u n ks) q s').eval H) := by
  obtain ⟨⟨pw, b, sl, cl⟩, s⟩ := s
  obtain ⟨st, ⟨_, b', sl', _⟩, s'⟩ := s'
  obtain ⟨h, ⟨⟩, ⟨⟩, h₁, h₂⟩ := h
  have k := fun nb q hq => (focus_step (S := S.fresh) hu (S.secsOf_lookup ks) H nb q hq h
    hb).mono_support (Ψ := fun o o' => b.keys ≤ o.2.1.keys ∧ _) fun o ho _ _ x =>
      ⟨(bookIf_book (u := u) (n := n) ho).1, x⟩
  have g := fun q => (k true q (.inl rfl)).mono (Ψ := fun o o' => FBad u n o.2.1 ∨ (o.1 = o'.1 ∧
      PRel X u n ks (⟨pw, o.2.1, sl, cl⟩, o.2.2) (o'.2.1, ⟨pw, o'.2.2.1, sl', cl⟩, o'.2.2.2)))
    (fun _ _ x => x.2.imp_right fun y => ⟨y.1, y.2, rfl, rfl,
      fun a ha => ⟨(h₁ a ha).1, (h₁ a ha).2.trans_le x.1⟩, h₂⟩) le_rfl
  have same : PRel X u n ks (⟨pw, b, sl, cl⟩, s) (st, ⟨pw, b', sl', cl⟩, s') := ⟨h, rfl, rfl, h₁, h₂⟩
  cases q <;> simp only [vicC, focC]
  · rw [eval_map, eval_map]; exact Lift.map_iff (g _)
  · split_ifs
    · exact Lift.pure (.inr ⟨trivial, same⟩)
    · simp only [eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => .inr ⟨trivial, h, rfl, rfl, h₁, h₂⟩
  · rename_i i t
    cases pw
    · exact Lift.pure (.inr ⟨rfl, same⟩)
    simp only [Option.elim, eval_map]
    refine Lift.map_iff ((k false _ (.inr ⟨_, _, _, rfl⟩)).mono (fun _ _ x => x.2.imp_right
      fun y => ⟨y.1, y.2, rfl, rfl, fun a ha => ?_, ?_⟩) le_rfl) <;> dsimp only at * <;> split_ifs at * with c
    · rcases List.mem_insert_iff.1 ha with rfl | ha
      · exact ⟨List.mem_insert_self, (h.lt c).trans_le x.1⟩
      · exact ⟨List.mem_insert_of_mem (h₁ a ha).1, (h₁ a ha).2.trans_le x.1⟩
    · exact ⟨List.mem_insert_of_mem (h₁ a ha).1, (h₁ a ha).2.trans_le x.1⟩
    · exact h₂.insert
    · exact h₂
  iterate 2
    cases pw
    · exact Lift.pure (.inr ⟨rfl, same⟩)
    · simp only [Option.elim, eval_map]; exact Lift.map_iff (g _)
  · simp only [eval_map, PMF.map_comp]
    exact Lift.of_map _ _ _ fun _ _ => .inr ⟨rfl, h, rfl, rfl, h₁, h₂⟩

theorem named_of_rel {g p ks x s s'} (h : PRel X u n ks s s') (w : X.mute.named g p (x, s.1) = true)
    (hn : ∀ k ∈ s.1.stolen, k.1 < s.1.book.keys → k.1 = n) (hs : s.1.stolen.Nodup) :
    X.mute.named g p (x, s'.2.1) = true := by
  classical
  obtain ⟨a, b, -⟩ := of_decide_eq_true w
  refine decide_eq_true ⟨h.pw ▸ a, le_trans ?_ b, fun k hk => ?_⟩
  · simp only [guesses]
    rw [← List.sum_toFinset _ h.nodup, ← List.sum_toFinset _ hs]
    refine (Finset.sum_le_sum fun k _ => ?_).trans (Finset.sum_le_sum_of_subset fun k hk =>
      List.mem_toFinset.2 (h.stolen k (List.mem_toFinset.1 hk)).1)
    rw [← show s.1.book.cnt = s'.2.1.book.cnt from h.srv.cnt]
    exact Nat.add_le_add_left (h.srv.given.append h.srv.tested).countP_le _
  · rw [show s'.2.1.book.corrupt = _ from h.srv.corrupt, hn k (h.stolen k hk).1 (h.stolen k hk).2]
    simp [butOne]

theorem vicC_nodup {h : S.Srvs} {q s o} (hs : s.1.stolen.Nodup)
    (ho : o ∈ ((vicC X h q s).eval H).support) : o.2.1.stolen.Nodup := by
  obtain ⟨⟨pw, b, st, cl⟩, s⟩ := s
  cases q <;> cases pw <;> simp only [vicC, Option.elim, Option.isSome, Bool.false_eq_true, if_true,
    if_false, eval_map, PMF.mem_support_map_iff, pure_def, eval_pure,
    PMF.mem_support_pure_iff] at ho <;>
    first | (subst ho; exact hs) | (obtain ⟨o, -, rfl⟩ := ho; first | exact hs | exact hs.insert)

variable {τ : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)

theorem pw_focus_keys (g p) (hu : Calls B (Pw.srvW Srv.wKey) u) {ks : List S.Minted}
    (hl : ks.length = u) :
    Ex ((M.at H e t).run (serve (M := M) (vicC X (S.fresh.preset (ks[·]?))) B ({}, {})))
        (fun o => if X.mute.named₁ g p (o.1, o.2.1) = true then 1 else 0) ≤
      ∑ n ∈ Finset.range (u + 1), Ex ((M.at H e t).run (serve (M := M)
        (focC X u (ks.map S.given) (S.secsOf u n ks))
        B ({}, { book := openBook u n }, { keys := ks.map Prod.snd })))
        fun o => if X.mute.named g p (o.1, o.2.2.1) = true then 1 else 0 := by
  classical
  have m : ∀ o ∈ ((M.at H e t).run (serve (M := M) (vicC X (S.fresh.preset (ks[·]?))) B
      ({}, {}))).support, o.2.1.book.keys ≤ u ∧ Sane o.2.1.book ∧ o.2.1.stolen.Nodup := fun o ho =>
    ⟨(serve_measure e t (h := vicC X (S.fresh.preset (ks[·]?))) (fun s => s.1.book.keys)
        (fun q s o ho => (vicC_book (u := u) (n := 0) X ho).1) hu _ o ho).trans_eq (Nat.zero_add u),
      serve_inv e t (h := vicC X (S.fresh.preset (ks[·]?)))
        (fun s => Sane s.1.book ∧ s.1.stolen.Nodup) (fun q s h o ho =>
        ⟨(vicC_book (u := u) (n := 0) X ho).2.2 h.1, vicC_nodup X h.2 ho⟩) B (s := ({}, {}))
        ⟨fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩ o (by rwa [at_serve H e t])⟩
  refine ex_le_sum_lift _ (fun o => if h : ∃ k ∈ o.2.1.stolen, k.1 < o.2.1.book.keys then
    h.choose.1 else u) (fun _ => by split_ifs <;> simp) (fun o ho _ => ?_) fun n hn => ?_
  · rw [Finset.mem_range]; split_ifs with c
    · have := c.choose_spec.2; have := (m o ho).1; omega
    · omega
  rw [← at_serve H e t, ← at_serve H e t]
  refine (serve_until_bad e t (h := vicC X (S.fresh.preset (ks[·]?)))
    (h' := focC X u (ks.map S.given) (S.secsOf u n ks)) (PRel X u n ks) (fun s => FBad u n s.1.book) (fun _ => False)
    (fun q s b o ho => (vicC_book X ho).2.1 b) (fun _ _ h => h.elim) (fun q s s' h b _ =>
      (focC_step X hl q s s' h b).mono (fun _ _ x => x.imp_right .inr) le_rfl) B
    (s := ({}, {})) (s' := ({}, { book := openBook u n }, { keys := ks.map Prod.snd }))
    ⟨FRel.start S.fresh ks, rfl, rfl, fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩).mono_support ?_
  rintro ⟨x, s⟩ ho ⟨x', s'⟩ - h hn
  obtain ⟨m₁, m₂, m₃⟩ := m _ (by rwa [at_serve H e t] at ho)
  by_cases w : X.mute.named₁ g p (x, s.1) = true
  swap; · simp [w]
  obtain ⟨w₁, w₂⟩ := Bool.and_eq_true_iff.1 w
  replace w₂ : OneKey s.1.book s.1.stolen := of_decide_eq_true w₂
  dsimp only at hn m₁ m₂ m₃
  have one : ∀ k ∈ s.1.stolen, k.1 < s.1.book.keys → k.1 = n := fun k a b => by
    have c : ∃ k ∈ s.1.stolen, k.1 < s.1.book.keys := ⟨k, a, b⟩
    rw [dif_pos c] at hn
    exact (w₂ _ a _ c.choose_spec.1 b c.choose_spec.2).trans hn
  rcases h with (h | h) | h | ⟨rfl, h⟩
  · exfalso
    split_ifs at hn with c
    · exact (of_decide_eq_true w₁).2.2 _ c.choose_spec.1 (hn ▸ h)
    · have := m₂ _ h; omega
  · exact absurd m₁ (not_le.2 h)
  · exact h.elim
  · simp [w, named_of_rel X h w₁ one m₃]

theorem pw_focus_at (g p) (hu : Calls B (Pw.srvW Srv.wKey) u) :
    Pr ((M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers
      (X.mute.named₁ g p <$> wrap (blankVictim X) B {}) {})) (· = true) ≤
      ∑ n ∈ Finset.range (u + 1), Pr ((M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers
        (pwPrf X g p (focus u n B)) {})) (· = true) := by
  classical
  have r : ∀ n, Pr ((M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers
      (pwPrf X g p (focus u n B)) {})) (· = true) = Ex ((S.keys u).eval H) fun ks =>
      Ex ((M.at H e t).run (serve (M := M) (focC X u (ks.map S.given) (S.secsOf u n ks))
        B ({}, { book := openBook u n }, { keys := ks.map Prod.snd })))
        fun o => if X.mute.named g p (o.1, o.2.2.1) = true then 1 else 0 := fun n => by
    rw [pwPrf_focus, serve_opening, map_bind, at_run_hon_bind, pr_bind_ex]
    congr 1; funext ks
    rw [serve_map, serve_blank, serve_map, serve_wrap_of _ _ _ (serve_focusStep X _ _)]
    simp only [Functor.map_map]
    rw [run_map' (M := M.at H e t), pr_eq_ex, ex_map]
    exact ex_congr _ fun _ _ => by congr
  have l : Pr ((M.at H e t).run (Prod.fst <$> serve (M := M) S.fresh.servers
      (X.mute.named₁ g p <$> wrap (blankVictim X) B {}) {})) (· = true) =
      Ex ((S.keys u).eval H) fun ks =>
      Ex ((M.at H e t).run (serve (M := M) (vicC X (S.fresh.preset (ks[·]?))) B ({}, {})))
        fun o => if X.mute.named₁ g p (o.1, o.2.1) = true then 1 else 0 := by
    rw [run_map' (M := M.at H e t), ← at_serve H e t, serve_early_at e t S.fresh_fresh u,
      PMF.map_bind, pr_bind_ex, keys_fresh_eq]
    congr 1; funext ks
    rw [at_serve H e t, serve_map, serve_blank]
    simp only [Functor.map_map]
    rw [run_map' (M := M.at H e t), PMF.map_comp, pr_eq_ex, ex_map]
    exact ex_congr _ fun _ _ => by simp only [Function.comp]; congr
  simp only [r, l, ex_sum]
  exact ex_mono _ fun ks hk => pw_focus_keys X e t g p hu (keys_length hk)

/-- **Password guessing** with all stolen outputs under one key, from the case that all other keys
are corrupt. `qH` bounds the hash queries of `pwPrf`. -/
theorem pw_focus {ok} (hM : M.Pointwise ok) {ε} (hK : S.KdfCore M ε) (g p) {qH}
    (hH : Model.Hashes (pwPrf X g p B) qH) (hu : Calls B (Pw.srvW Srv.wKey) u) :
    S.pwAdv₁ g p B ≤ S.simAdv X false ⊤ (S.pwEnv₁ g p B) + ε qH u +
      ∑ n ∈ Finset.range (u + 1), S.fresh.real (pwPrf X g p (focus u n B)) true := by
  have a : S.real (S.named₁ g p <$> wrap S.victim B {}) = S.withClients ⊤ (S.pwEnv₁ g p B) :=
    pw_jointF (T := S) rfl rfl rfl S.victim (fun pw => S.pwClient (pw.elim [] Prod.fst))
      (fun _ _ _ => rfl) (fun _ _ => rfl) Eq rfl
      (fun _ _ _ _ _ e => e ▸ Lift.refl _ fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun x w b s => S.named₁ g p (x, ⟨w, b, s, {}⟩)) B
  have b : S.real (X.mute.named₁ g p <$> wrap (blankVictim X) B {}) =
      (S.simulated X false).withClients ⊤ (S.pwEnv₁ g p B) :=
    simulated_pwF X hM false (fun x w b s => S.named₁ g p (x, ⟨w, b, s, {}⟩)) B
  have c := (hK (X.mute.named₁ g p <$> wrap (blankVictim X) B {}) qH u ((Cost.unmap hH).map _)
    ((Cost.unmap (calls_pwPrf ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hu g p)).map _)
    (· = true)).1
  have d := hM.pr_le_sum (Finset.range (u + 1)) (a := fun _ => 1) (ε := 0) (E := (· = true))
    (c := Prod.fst <$> serve (M := M) S.fresh.servers
      (X.mute.named₁ g p <$> wrap (blankVictim X) B {}) {}) (B := fun _ => Bool)
    (d := fun n => Prod.fst <$> serve (M := M) S.fresh.servers (pwPrf X g p (focus u n B)) {})
    (F := fun _ => (· = true)) fun H _ τ e t => by
      simp only [one_mul, add_zero]; exact pw_focus_at (H := H) X e t g p hu
  simp only [one_mul, add_zero] at d
  rw [pwAdv₁, a]
  refine (le_add_adv _ ((S.simulated X false).withClients ⊤ (S.pwEnv₁ g p B))).trans ?_
  rw [add_comm, add_assoc, ← b]
  refine add_le_add (by rw [b]; rfl) ?_
  simp only [← pr_true_eq]
  exact c.trans ((add_comm ..).trans_le (add_le_add le_rfl d))

/-- With one key the extra condition always holds. -/
theorem pwAdv_eq_one (g p) (hu : Calls B (Pw.srvW Srv.wKey) 1) :
    S.pwAdv g p B = S.pwAdv₁ g p B := by
  have st : ∀ q (v : S.Victim), (S.victim (M := M) q v).Ends
      fun o => o.2.book.keys ≤ v.book.keys + Pw.srvW Srv.wKey q := by
    have a : ∀ {α β} (c : M.Adv Srv (Srv.Ans Leak) α) (f : α → β) {P : β → Prop}, (∀ a, P (f a)) →
        (f <$> c).Ends P := fun c f P h => Ends.bind' _ fun a => .pure _ (h a)
    rintro q ⟨pw, b, sl, cl⟩
    cases q <;> cases pw <;> simp only [victim, noted, Option.elim, Option.isSome, Functor.map_map,
      Bool.false_eq_true, if_true, if_false] <;>
      first | exact .pure _ (Nat.le_add_right ..) | exact a _ _ fun _ => note_keys .. |
        exact a _ _ fun _ => Nat.le_add_right ..
  have : ∀ {m} (v : S.Victim), Calls B (Pw.srvW Srv.wKey) m →
      (wrap S.victim B v).Ends fun o => o.2.book.keys ≤ v.book.keys + m := fun v h => by
    clear hu
    rw [wrap_eq]
    unfold Calls at h
    induction h generalizing v with
    | pure a m => exact .pure _ (Nat.le_add_right ..)
    | sample p k m _ ih => exact .sample _ _ fun b => ih b v
    | query q k m _ ih =>
      rcases q with q | q
      · exact .query _ _ fun r => (ih r v).mono fun _ x => x.trans (by omega)
      · exact (st q v).bind fun o ho => (ih o.1 o.2).mono fun _ x => by
          simp only [Sum.elim_inr] at *; omega
  rw [pwAdv, pwAdv₁]
  congr 2
  refine bind_congr_ends (this {} hu) fun o ho => congrArg pure ?_
  have : OneKey o.2.book o.2.stolen := fun k _ k' _ a b => by
    have : o.2.book.keys ≤ 0 + 1 := ho
    omega
  simp only [named₁, this, decide_true, Bool.and_true]; rfl

end Final.Scheme
end Sylvanite
