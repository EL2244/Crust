import Model.SKC.LaW3
namespace E2E.SKC.W
open Lean.Grind MM Fields Classical Skel E2E.PC
variable {U : Setup} {cap : Caps} {E : Env} {s : World} {h : VH} {tab : TieTab} {fr : FR}

theorem fixCall_of {t n : Nat} {P : Proc} {ns cs} {x : Reply} (hP : s.procs[t]? = some P) (hd : P.dead = false)
    (hr : P.run = some (n, ns)) (hc : P.cs = some cs) (hk : P.hd.kind = .keygen) (l : cs.length = 22)
    (f : x.com.sum.Len (2865, 2865) ∧ x.com.word = .none) : fixCall s t x = some (n, ⟨P.hd, P.name, ns⟩, x.com.sum) := by
  simp only [fixCall, hP, hd, hr, hc]
  rw [if_pos ⟨hk, l, f⟩]

theorem reply_ok (I : PA.Inv U E s h cap) (W : WI U s h tab fr) (t : Nat) (x : Reply) (hf : fixCall s t x = none) :
    Along (ctrl U cap E false s (.reply t x)) h (KW U tab fr) ∧ Seeds (fun _ => False) (ctrl U cap E false s (.reply t x)) := by
  simp only [ctrl]; split
  · split
    · rename_i P hP _ _ _ n ns _ hr hc
      refine ⟨fun a ha => ?_, seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => seeds_coordinator⟩
      cases a with
      | out o =>
        cases o with
        | pass => exact along_passed I W hP hr hc ha
        | _ => exact W.call nostoreL
      | _ => exact along_fail
    · rename_i P hP _ _ _ n ns cs hd hr hc
      split
      · rename_i hk
        exact ⟨along_keygenPost I W hP hr hc hk x (.inl rfl),
          seeds_keygenPost fun l f => by rw [fixCall_of hP hd hr hc hk l f] at hf; cases hf⟩
      · exact ⟨along_batchPost W hP ‹_› hc, seeds_batchPost⟩
      · exact ⟨along_lastEcho I W hP hr hc (.inr ‹_›), seeds_lastEcho⟩
    · exact ⟨W, trivial⟩
  · exact ⟨W, trivial⟩

theorem plain_ok (I : PA.Inv U E s h cap) (W : WI U s h tab fr) (q : Cmd)
    (hq : ∀ t x, q = .reply t x → fixCall s t x = none) :
    Along (ctrl U cap E false s q) h (KW U tab fr) ∧ Seeds (fun _ => False) (ctrl U cap E false s q) := by
  have sd : ∀ {s' : World}, s'.procs = s.procs → s'.runs = s.runs → s'.disk = s.disk → s'.mark = s.mark → s'.tags = s.tags →
      WI U s' h tab fr := fun a b => W.side [] (by rw [a, List.append_nil]) nofun (b ▸ List.prefix_refl _)
  cases q with
  | hash x => exact ⟨(along_liftV W _).bind fun _ _ y => y, (seeds_liftV _).bind fun _ => trivial⟩
  | okRun p a => exact ⟨sd rfl rfl rfl rfl rfl, trivial⟩
  | approve p a => simp only [ctrl]; split <;> exact ⟨sd rfl rfl rfl rfl rfl, trivial⟩
  | withdraw p a => exact ⟨sd rfl rfl rfl rfl rfl, trivial⟩
  | holds r b => exact ⟨sd rfl rfl rfl rfl rfl, trivial⟩
  | peek hd name ns i link known =>
    have go : ∀ {s' : World} {h' n}, WI U s' h' tab fr →
        Along (askOut (.peek n i link known) fun o => (.ret (.out o, s') : CP)) h' (KW U tab fr) := fun W' a _ => by
      cases a with
      | out o => exact W'.call nostoreL
      | _ => exact along_fail
    simp only [ctrl, preview]; split
    · exact ⟨W, trivial⟩
    split
    · exact ⟨go W, seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => trivial⟩
    split
    · exact ⟨along_fail, seeds_fail⟩
    · exact ⟨fun _ _ => go ((W.call nostoreL).side [] (List.append_nil _).symm nofun (List.prefix_append _ _) rfl rfl rfl),
        fun _ ⟨_, e⟩ => (nomatch e), fun _ => seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => trivial⟩
  | task p hd name =>
    simp only [ctrl]; split
    · exact ⟨W, trivial⟩
    split
    · exact ⟨W.side [_] rfl (fun _ y => by cases List.mem_singleton.1 y; rfl) (List.prefix_refl _) rfl rfl rfl, trivial⟩
    split
    · exact ⟨W.side [_] rfl (fun _ y => by cases List.mem_singleton.1 y; rfl) (List.prefix_refl _) rfl rfl rfl, trivial⟩
    · exact ⟨W, trivial⟩
  | drop t =>
    simp only [ctrl]; split
    · exact ⟨wi_dead W ‹_›, trivial⟩
    · exact ⟨W, trivial⟩
  | first t ns intact known =>
    simp only [ctrl]; split
    · split
      · exact ⟨W, trivial⟩
      · rename_i P hP hx
        have hr : P.run = none := by cases e : P.run <;> simp_all
        exact ⟨along_first W hP hr ((I.1.procs t P hP).idle hr), seeds_first⟩
    · exact ⟨W, trivial⟩
  | fin t =>
    simp only [ctrl]; split
    · split
      · refine ⟨fun a ha => ?_, seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => seeds_coordinator⟩
        cases a with
        | out o =>
          cases o with
          | pass => exact ha.elim
          | _ => exact W.call nostoreL
        | _ => exact along_fail
      · exact ⟨W, trivial⟩
    · exact ⟨W, trivial⟩
  | reply t x => exact reply_ok I W t x (hq t x rfl)
  | request t J M =>
    simp only [ctrl]; split
    · split
      · exact ⟨along_begin W ‹_›, seeds_begin⟩
      · exact ⟨W, trivial⟩
    · exact ⟨W, trivial⟩
  | phase t u x =>
    simp only [ctrl]; split
    · split
      · split
        · exact ⟨W, trivial⟩
        · exact ⟨along_online W ‹_›, seeds_online⟩
      · exact ⟨W, trivial⟩
    · exact ⟨W, trivial⟩
  | free t u j x => exact ⟨along_keyed W, seeds_keyed⟩

theorem fixCall_some {t : Nat} {x : Reply} {y} (e : fixCall s t x = some y) : ∃ P n ns cs, s.procs[t]? = some P ∧ P.dead = false ∧
    P.run = some (n, ns) ∧ P.cs = some cs ∧ P.hd.kind = .keygen ∧ cs.length = 22 ∧
    (x.com.sum.Len (2865, 2865) ∧ x.com.word = .none) ∧ y = (n, ⟨P.hd, P.name, ns⟩, x.com.sum) := by
  unfold fixCall at e
  split at e
  · split at e
    · split at e
      · rename_i P a _ _ _ n ns cs b c d f
        cases e; exact ⟨P, n, ns, cs, a, b, c, d, f.1, f.2.1, f.2.2, rfl⟩
      · cases e
    · cases e
  · cases e

theorem fix_ok (I : PA.Inv U E s h cap) (W : WI U s h tab fr) {t x n r d} (e : fixCall s t x = some (n, r, d)) (r₀ : Rid) :
    (∃ i cs, h.Passed n i cs) ∧ s.runs[n]? = some r ∧ r.hd.kind = .keygen ∧ Seeds (· = n) (ctrl U cap E false s (.reply t x)) ∧
      Along (ctrl U cap E false s (.reply t x)) h (KW U tab (if fr n = none then upd fr n (some (r₀, d)) else fr)) := by
  obtain ⟨P, n', ns, cs, hP, hd, hr, hc, hk, l, f, y⟩ := fixCall_some e
  cases y
  have R := (I.1.procs t P hP).run n ns hr
  obtain ⟨c0, p, _⟩ := (R.2.2.2 cs hc).pass
  have c : ctrl U cap E false s (.reply t x) = keygenPost U E s t P n ns cs x := by simp only [ctrl, hP, hd, hr, hc, hk]
  rw [c]
  refine ⟨⟨_, c0, p⟩, R.1, hk, seeds_keygenPost fun _ _ => rfl,
    along_keygenPost I W hP hr hc hk x (.inr ⟨l, f, fun m r d y => ?_⟩)⟩
  split at y
  · by_cases z : m = n
    · subst z; rw [PA.upd_self] at y; cases y; exact .inr ⟨rfl, rfl⟩
    · rw [PA.upd_ne _ _ z] at y; exact .inl y
  · exact .inl y

end E2E.SKC.W
