import MoulinHelped.Threshold.Proof.Inv
import MoulinHelped.Threshold.Proof.Step
open Common.Threshold MoulinHelped.Lineage
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch MoulinHelped.ByteMove.Tie
open MoulinHelped.Approvals (Does Moved early late pubs Flew honest)
open MoulinHelped.Lineage (Made Next)
open MoulinHelped.Linking.Keep (Numbers rid_cons)
variable {G : Setup} {o : Oracles} {w : Log (scheme G)} {st : Party G → Machine G} {z z' : GameState G}

theorem exists_honest (hG : G.Ok) {ρ} {S : Finset (Party G)} (sub : S ⊆ G.members ρ) (ne : (G.members ρ).Nonempty) (big : G.threshold ρ ≤ #S) :
    ∃ j ∈ S, j ∉ G.corrupt := by
  by_contra h
  push Not at h
  have a := (hG.2 ρ).2.1
  have b := ((hG.2 ρ).2.2.resolve_left ne.ne_empty).1.2
  have c := card_le_card (show S ⊆ G.members ρ ∩ G.corrupt from fun x v => mem_inter.2 ⟨sub v, h x v⟩)
  omega
theorem formed_same {u v : GameState G} (h : v.2 = u.2) : formed v = formed u := by unfold formed; rw [h]
theorem get_lt {A : Type} {l : List A} {c : ℕ} {a} (h : l[c]? = some a) : c < l.length := (List.getElem?_eq_some_iff.1 h).1
theorem late_same {u v : GameState G} (h : v.2 = u.2) : late v = late u := by unfold late; rw [h]
theorem pubs_same {u v : GameState G} (h : v.2 = u.2) : pubs v = pubs u := by unfold pubs; rw [h]
theorem stay_of {u v : GameState G} (h : late v = late u) (c : ℕ) (j d) (e : (late u)[c]? = some (j, d)) :
    ∃ d', (late v)[c]? = some (j, d') ∧ d'.task = d.task ∧ d'.sid = d.sid := ⟨d, h ▸ e, rfl, rfl⟩

theorem Inv.trans (hG : G.Ok) (J : Inv w st z) {i n x r} (fresh : x.isLeft → ∀ t, ¬ w.Started i n t) (T : Trans o i n (st i) z x r z') :
    Inv (w.add (.step i n x r.1.1 r.1.2)) (update st i r.2) z' := by
  have here {c y l} : (w.add (.step i n (.inl c) y l)).Started i n c := ⟨_, _, List.mem_cons_self⟩
  have g {x y l} : Grown w (w.add (.step i n x y l)) := grown_add ..
  cases T with
  | idle =>
    exact J.next fresh J.core (.refl J.core.sane) (List.Subset.refl _) nofun (fun _ => .inl) (fun j n' c d u _ => (J.first _ _ _ _ u).1)
      (fun _ _ _ => .inl) (stay_of rfl) (fun _ _ _ _ => .inl) nofun (fun _ => .inl) (fun _ => .inl) fun _ _ _ _ _ => .inl
  | begin t y _ d =>
    obtain ⟨core, ⟨e, mv⟩, nx, sub⟩ := Lineage.step hG o (.start i t) trivial J.core d
    have ext {c : ℕ} {a} (h : (early z)[c]? = some a) : (early z')[c]? = some a := by
      rcases mv with u | u
      exacts [u.2 ▸ h, u.2.1 ▸ get_append h]
    refine J.next fresh core nx.lasts sub nofun (fun a m => ?_) (fun j n' c d u _ => ext (J.first _ _ _ _ u).1) (fun n' c d u => ?_)
      (stay_of (late_same e)) (fun n' c d b u => .inl ?_) nofun (fun _ m => .inl (pubs_same e ▸ m)) (fun _ m => .inl (formed_same e ▸ m))
      fun _ _ _ _ _ u => .inl ?_
    · rcases mv with u | u
      · exact .inl (u.2 ▸ m)
      · exact (List.mem_append.1 (u.2.1 ▸ m)).imp_right fun m => ⟨n, by rw [List.mem_singleton.1 m]; exact here⟩
    · dsimp only at u; split_ifs at u with s
      swap; · exact .inl u
      rcases lookup_cons' u with ⟨rfl, v⟩ | v
      swap; · exact .inl v.2
      cases v
      refine .inr ⟨rfl, ?_, here, fun n' d' v => absurd (get_lt (J.first _ _ _ _ v).1) (lt_irrefl _)⟩
      rw [(mv.resolve_left fun v => v.1 (sent_iff.1 s)).2.1]; simp
    · dsimp only at u; split_ifs at u
      exacts [(List.mem_cons.1 u).resolve_left nofun, u]
    · dsimp only at u; split_ifs at u
      exacts [(List.mem_cons.1 u).resolve_left nofun, u]
  | stop c d y _ e dn =>
    obtain ⟨core, mv, nx, sub⟩ := Lineage.step hG o (.abort c) trivial J.core dn
    exact J.next fresh core nx.lasts sub nofun (fun _ m => .inl (mv.1 ▸ m)) (fun j n' c d u _ => mv.1 ▸ (J.first _ _ _ _ u).1)
      (fun n' c d u => .inl ((lookup_cons' u).resolve_left (fun v => nomatch v.2)).2) (stay_of (late_same mv.2))
      (fun _ _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) nofun (fun _ m => .inl (pubs_same mv.2 ▸ m))
      (fun _ m => .inl (formed_same mv.2 ▸ m)) fun _ _ _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)
  | wave _ msg sid ts n₀ c d y _ mem rid who dn =>
    obtain ⟨core, ⟨e, p, mv⟩, nx, sub⟩ := Lineage.step hG o (.online (.sign c ts msg)) trivial J.core dn
    obtain ⟨⟨d₀, at₀, t₀, r₀⟩, -⟩ := J.second _ _ _ _ _ mem
    refine J.next fresh core nx.lasts sub nofun (fun _ m => .inl (e ▸ m)) (fun j n' c d u _ => e ▸ (J.first _ _ _ _ u).1) (fun n' c d u => .inl ?_)
      (fun c j d u => ?_) (fun n' c' d' b u => ?_) nofun (fun _ m => .inl (p ▸ m)) (fun τ m => ?_) fun _ _ _ _ _ u => .inl ?_
    · dsimp only at u; split_ifs at u
      exacts [((lookup_cons' u).resolve_left fun v => nomatch v.2).2, u]
    · rcases mv with v | ⟨-, _, _, -, -, v, -⟩
      exacts [stay_of (congrArg late v.2) c j d u, ⟨d, v ▸ get_append u, rfl, rfl⟩]
    · dsimp only at u; split_ifs at u with s
      swap; · exact .inl u
      rcases List.mem_cons.1 u with u | u
      swap; · exact .inl u
      cases u
      obtain ⟨-, j, d₁, a₁, bt, v, -⟩ := mv.resolve_left fun v => v.1 (sent_iff.1 s)
      cases at₀.symm.trans a₁
      refine .inr ⟨⟨⟨d₀.task, { request := (ts, msg) } :: d₀.past⟩, by rw [v]; simp, t₀, (rid_cons (r₀.trans rid)).trans rid.symm⟩, fun tz => ?_⟩
      have ok := (J.core.duty.second _ (List.mem_of_getElem? at₀)).1.1
      rw [← t₀] at tz
      rcases ht : d₀.task with _ | ⟨S, key, K⟩ | _ <;> simp only [ht] at ok tz bt
      · cases bt
      · have : 4 ≤ K.attempts := ok.2.2.2.1
        have : K.attempts = 0 := tz
        omega
      · cases bt
    · rcases mv with v | ⟨-, j, d₁, a₁, -, -, v⟩
      · exact .inl (v.2 ▸ m)
      cases at₀.symm.trans a₁
      refine (fresh_formed v τ m).imp_right fun u S' key' K' r past e' _ kp => ?_
      subst u
      obtain ⟨S, key, K, task, rfl⟩ := who.resolve_left (· (t₀ ▸ kp))
      have := t₀.trans task
      rw [this] at e'; cases e'
      exact ⟨sid, rid_cons (r₀.trans rid), n, by rw [show (⟨d₀.task, _⟩ : Transcript G).task = d.task from t₀]; exact here⟩
    · dsimp only at u; split_ifs at u
      exacts [(List.mem_cons.1 u).resolve_left nofun, u]
  | opening S key K msg sid ts n₀ c d mem rid task =>
    exact J.next fresh J.core (.refl J.core.sane) (List.Subset.refl _) nofun (fun _ => .inl) (fun j n' c d u _ => (J.first _ _ _ _ u).1)
      (fun n' c d u => .inl ((lookup_cons' u).resolve_left (fun v => nomatch v.2)).2) (stay_of rfl)
      (fun _ _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left nofun)) nofun (fun _ => .inl) (fun _ => .inl)
      fun _ _ _ _ _ u => (List.mem_cons.1 u).symm.imp_right fun v => by
        cases v; exact ⟨(J.second _ _ _ _ _ mem).1, S, key, K, sid, task, rid, here⟩
  | brief c d ts msg x y _ e' lk dn =>
    obtain ⟨core, ⟨e, p, mv⟩, nx, sub⟩ := Lineage.step hG o (.online (.fastSign c ts msg x)) trivial J.core dn
    obtain ⟨⟨d₀, at₀, t₀, r₀⟩, S, key, K, sid, task, rid, asked⟩ := J.opening _ _ _ _ _ _ (lookup_mem lk)
    refine J.next fresh core nx.lasts sub nofun (fun _ m => .inl (e ▸ m)) (fun j n' c d u _ => e ▸ (J.first _ _ _ _ u).1)
      (fun n' c d u => .inl ((lookup_cons' u).resolve_left fun v => ?_).2) (fun c j d u => ?_)
      (fun n' c' d' b u => .inl ((List.mem_cons.1 u).resolve_left fun v => ?_)) nofun (fun _ m => .inl (p ▸ m)) (fun τ m => ?_)
      fun _ _ _ _ _ u => .inl ((List.mem_cons.1 u).resolve_left fun v => ?_)
    · have := v.2; split_ifs at this <;> cases this
    · rcases mv with v | ⟨-, _, _, -, -, v, -⟩
      exacts [stay_of (congrArg late v.2) c j d u, ⟨d, v ▸ get_append u, rfl, rfl⟩]
    · split_ifs at v <;> cases v
    · rcases mv with v | ⟨-, j, d₁, a₁, -, -, v⟩
      · exact .inl (v.2 ▸ m)
      cases at₀.symm.trans a₁
      refine (fresh_formed v τ m).imp_right fun u S' key' K' r past e' _ kp => ?_
      subst u
      have := t₀.trans task
      rw [this] at e'; cases e'
      exact ⟨sid, rid_cons (r₀.trans rid), n, by rw [show (⟨d₀.task, _⟩ : Transcript G).task = d.task from t₀]; exact g.started asked⟩
    · split_ifs at v <;> cases v
  | onward c r x y _ rel pl dn hr =>
    obtain ⟨core, ⟨e, p, mv⟩, nx, sub⟩ := Lineage.step hG o (.online (.fastNext c r x)) pl J.core dn
    refine J.next fresh core nx.lasts sub (fun k m => nomatch hr _ m) (fun _ m => .inl (e ▸ m)) (fun j n' c d u _ => e ▸ (J.first _ _ _ _ u).1)
      (fun _ _ _ => .inl) (fun c' j d u => ?_) (fun _ _ _ _ => .inl) nofun (fun _ m => .inl (p ▸ m)) (fun τ m => ?_) fun _ _ _ _ _ => .inl
    · rcases mv with v | ⟨j₁, d₁, a₁, -, v, -⟩
      · exact stay_of (congrArg late v.2) c' j d u
      by_cases q : c = c'
      · subst q; cases a₁.symm.trans u
        obtain ⟨I, hI⟩ := late_rid J.core a₁
        exact ⟨⟨d.task, r :: d.past⟩, by rw [v, List.getElem?_set_self (get_lt a₁)], rfl, (rid_cons hI).trans hI.symm⟩
      · exact ⟨d, by rw [v, List.getElem?_set_ne q, u], rfl, rfl⟩
    · rcases mv with v | ⟨j₁, d₁, a₁, -, -, v⟩
      · exact .inl (v.2 ▸ m)
      refine (fresh_formed v τ m).imp_right fun u S key K r' past e' ne => (ne ?_).elim
      subst u
      cases (List.cons.inj (congrArg Transcript.past e' :)).1; exact pl
  | early c d r p y _ e pl dn =>
    obtain ⟨core, mv, nx, sub⟩ := Lineage.step hG o (.reply c r p) pl J.core dn
    obtain ⟨at₀, st₀⟩ := J.first _ _ _ _ e
    rcases mv with ⟨nf, e₁, e₂⟩ | ⟨j, d₁, a₁, e₁, mv⟩
    · refine J.next fresh core nx.lasts sub nofun (fun _ m => .inl (e₁ ▸ m)) (fun j n' c d u _ => e₁ ▸ (J.first _ _ _ _ u).1) (fun n' c d u => .inl ?_)
        (stay_of (late_same e₂)) (fun n' c d b u => .inl ?_) nofun (fun _ m => .inl (pubs_same e₂ ▸ m))
        (fun _ m => .inl (formed_same e₂ ▸ m)) fun _ _ _ _ _ u => .inl ?_
      all_goals simp only [late_same e₂, lt_irrefl, if_false, if_neg (mt sent_iff.1 nf)] at u
      exacts [((lookup_cons' u).resolve_left fun v => nomatch v.2).2, (List.mem_cons.1 u).resolve_left nofun, (List.mem_cons.1 u).resolve_left nofun]
    cases at₀.symm.trans a₁
    have begun : ∀ a ∈ early z', a ∈ early z ∨ ∃ n', (w.add (.step i n (.inr (.reply r p)) (y, none) [])).Started a.1 n' (commandOf a.2.task) :=
      fun a m => (List.mem_or_eq_of_mem_set (e₁ ▸ m)).imp_right fun u => ⟨n, by rw [u]; exact g.started st₀⟩
    have other {j n' c' d'} (u : (st j).lookup n' = some (.early c' d')) (ne : j ≠ i ∨ n' ≠ n) : (early z')[c']? = some (j, d') := by
      have v := (J.first _ _ _ _ u).1
      have : c ≠ c' := by
        rintro rfl
        cases at₀.symm.trans v
        exact ne.elim (· rfl) (· (J.apart _ _ _ _ _ _ u e))
      rw [e₁, List.getElem?_set_ne this, v]
    have keep (x : Run G) (hx : ∀ c' d', x = .early c' d' → c' = c ∧ d' = ⟨d.task, r :: d.past⟩) (j n' c' d')
        (u : (st j).lookup n' = some (.early c' d')) (v : j ≠ i ∨ List.lookup n' ((n, x) :: st i) = some (.early c' d')) :
        (early z')[c']? = some (j, d') := by
      by_cases q : j = i
      swap; · exact other u (.inl q)
      subst q
      rcases lookup_cons' (v.resolve_left (· rfl)) with ⟨rfl, v'⟩ | v'
      · obtain ⟨a, b⟩ := hx _ _ v'.symm
        rw [a, b, e₁, List.getElem?_set_self (get_lt at₀)]
      · exact other u (.inr v'.1)
    rcases mv with ⟨e₂, -⟩ | ⟨-, -, e₂, e₃, fr⟩
    · refine J.next fresh core nx.lasts sub nofun begun (keep _ fun c' d' u => ?_) (fun n' c' d' u => ?_)
        (stay_of (late_same e₂)) (fun n' c d b u => .inl ?_) nofun (fun _ m => .inl (pubs_same e₂ ▸ m))
        (fun _ m => .inl (formed_same e₂ ▸ m)) fun _ _ _ _ _ u => .inl ?_
      all_goals simp only [late_same e₂, lt_irrefl, if_false] at u
      · split_ifs at u; cases u; exact ⟨rfl, rfl⟩
      · rcases lookup_cons' u with ⟨rfl, v⟩ | v
        swap; · exact .inl v.2
        split_ifs at v; cases v
        exact .inr ⟨rfl, by rw [e₁, List.getElem?_set_self (get_lt at₀)], g.started st₀, fun n' d' v => J.apart _ _ _ _ _ _ v e⟩
      · refine (List.mem_cons.1 u).resolve_left fun v => ?_
        split_ifs at v <;> cases v
      · refine (List.mem_cons.1 u).resolve_left fun v => ?_
        split_ifs at v <;> cases v
    · have lt : (late z).length < (late z').length := by rw [e₂]; simp
      have ok := (J.core.duty.first _ (List.mem_of_getElem? at₀)).1
      have plain : ByteMove.Tie.Plain (⟨d.task, r :: d.past⟩ : Transcript G) := by
        obtain ⟨a, m, u⟩ := List.mem_map.1 (List.mem_of_getElem? at₀)
        cases u; exact plain_cons pl (J.core.sane.plain.1 a m)
      refine J.next fresh core nx.lasts sub nofun begun (keep _ fun c' d' u => ?_) (fun n' c' d' u => .inl ?_)
        (fun c j d u => ⟨d, e₂ ▸ get_append u, rfl, rfl⟩) (fun n' c' d' b u => ?_) nofun (fun _ m => .inl (e₃ ▸ m)) (fun τ m => ?_) fun _ _ _ _ _ u => .inl ?_
      · rw [if_pos lt] at u; cases u
      · simp only [if_pos lt] at u; exact ((lookup_cons' u).resolve_left fun v => nomatch v.2).2
      · simp only [if_pos lt] at u
        refine (List.mem_cons.1 u).symm.imp_right fun v => ?_
        cases v
        refine ⟨⟨_, by rw [e₂]; simp, rfl, rfl⟩, fun tz => ?_⟩
        rw [Transcript.after_plain (d := ⟨d.task, r :: d.past⟩) (Task.plain_of_tries ok (by simpa using tz))]; exact g.started st₀
      · refine (fresh_formed fr τ m).imp_right fun u S key K r' past e' ne => (ne (after_head (past := past) plain ?_)).elim
        subst u; exact (congrArg Transcript.past e' :)
      · simp only [if_pos lt] at u; exact (List.mem_cons.1 u).resolve_left nofun
  | late c d b r p y _ key rel e pl dn hk hr =>
    obtain ⟨core, ⟨e₀, mv⟩, nx, sub⟩ := Lineage.step hG o (.online (.next c r p)) pl J.core dn
    obtain ⟨⟨d₀, at₀, t₀, r₀⟩, st₀⟩ := J.second _ _ _ _ _ (lookup_mem e)
    have notes (k) (m : Note.key k ∈ key.toList.map (fun k => Note.key (τ := types G) (holding G k).key) ++ rel) :
        ∃ a ∈ key, k = (holding G a).key := by
      rcases List.mem_append.1 m with m | m
      · obtain ⟨a, u, v⟩ := List.mem_map.1 m; cases v; exact ⟨a, by simpa using u, rfl⟩
      · cases hr _ m
    rcases mv with ⟨-, rfl⟩ | ⟨j, d₁, a₁, e₁, fr, pb⟩
    · exact J.next fresh core nx.lasts sub notes (fun _ => .inl) (fun j n' c d u _ => (J.first _ _ _ _ u).1) (fun _ _ _ => .inl)
        (stay_of rfl) (fun _ _ _ _ => .inl) (by rw [hk, if_neg (lt_irrefl _)]; nofun) (fun _ => .inl) (fun _ => .inl) fun _ _ _ _ _ => .inl
    cases at₀.symm.trans a₁
    obtain ⟨I, hI⟩ := late_rid J.core at₀
    have at₁ : (late z')[c]? = some (i, ⟨d₀.task, r :: d₀.past⟩) := by rw [e₁, List.getElem?_set_self (get_lt at₀)]
    have new (a) (pa : pubs z' = (i, a) :: pubs z) : (∃ t, w.Started i n (commandOf t) ∧ ∀ ρ, t = .keygen ρ → Made z' a ∧ a.committee = ρ) ∧
        key = some a ∧ ((i, a) ∈ pubs z ∨ ∃ k, Made z' k ∧ k.keyNo = a.keyNo ∧
          let w' := w.add (.step i n (.inr (.reply r p)) (y, key) (key.toList.map (fun k => .key (holding G k).key) ++ rel))
          (model G).Line w' true (holding G k) (holding G a) ∧ w'.Born (holding G k)) := by
      have ek : key = some a := by rw [hk, pa, if_pos (by simp)]; rfl
      obtain v | ⟨_, ⟨⟩, b', a', hb, kb, sto, num⟩ := nx.new
      · exact absurd (congrArg List.length (pa.symm.trans v)) (by simp [pubs, Approvals.Core.keys])
      cases (List.cons.inj (pa.symm.trans kb)).1
      have eb : b'.transcript = ⟨d₀.task, r :: d₀.past⟩ := by
        have : (late z')[c]? = some (b'.party, b'.transcript) := by simp [late, hb]
        exact (Prod.mk.inj (Option.some.inj (this.symm.trans at₁))).2
      have tz : d₀.task.attempts = 0 := by have := stores_tries sto.puts.1; rwa [eb] at this
      have started := st₀ (t₀ ▸ tz); rw [← t₀] at started
      have shape := num; obtain ⟨-, -, -, -, shape⟩ := shape; rw [eb] at shape
      rcases ht : d₀.task with ρ | _ | ⟨S, old, ρ⟩ <;> simp only [ht] at shape
      · have made : Made z' a := ⟨_, _, ρ, eb ▸ ht, sto, num⟩
        have seat : b'.party ∈ G.members a.committee := by
          have := (mem_sdiff.1 sto.seat).1; rw [eb, ht] at this; rw [shape.2]; simpa [Task.testers, Task.parties, Task.receivers] using this
        refine ⟨⟨_, started, fun ρ' e => ⟨made, by rw [ht] at e; cases e; exact shape.2⟩⟩, ek, .inr ⟨a, made, rfl, .first,
          .inr ⟨_, seat, _, rfl, n, .task (.keygen ρ), ?_, _, _, _, List.mem_cons_self, ?_⟩⟩⟩
        · rw [ht, ← shape.2] at started; rw [← shape.2]; exact g.started started
        · rw [ek]; exact List.mem_append_left _ List.mem_cons_self
      refine ⟨⟨_, started, fun ρ' e => by rw [ht] at e; cases e⟩, ek, .inr ?_⟩
      have ok := (J.core.duty.second _ (List.mem_of_getElem? at₀)).1.1
      have back (j) (m : j ∈ S) (u : j ∉ G.corrupt) := J.core.duty.facts.passed _ (List.mem_of_getElem? at₀) tz j
        (by rw [ht]; exact mem_sdiff.2 ⟨mem_union_left _ m, u⟩)
      rw [ht] at ok started
      obtain ⟨j, mj, hj⟩ := exists_honest hG ok.1 (ok.2.1.mono ok.1) ok.2.2.1
      obtain ⟨b₀, mb, e₁, e₂, -⟩ := back j mj hj
      obtain ⟨k, made, of, line, born⟩ := J.line _ (J.core.handed b₀ mb S old ρ (e₂.trans ht) (e₁ ▸ mj))
      have same : holding G a = ⟨(holding G old).key, committee G ρ⟩ := by rw [shape]; rfl
      have new : b'.party ∈ G.members ρ := by have := sto.puts.1; rw [eb, ht] at this; exact this.1
      refine ⟨k, made.mono nx.lasts, by rw [of, shape], same ▸ .next (g.line line) ⟨.task (.reshare S old ρ),
        enough_of ok.1 ok.2.2.1 fun c m u => ?_⟩ new ⟨_, rfl, n, _, g.started started, _, _, _, List.mem_cons_self, ?_⟩, g.born born⟩
      · obtain ⟨b₁, mb, e₁, e₂, -⟩ := back c m fun v => u ((g.2 c).2 ((J.bad c).2 v))
        obtain ⟨n', s⟩ := J.begun b₁ mb
        rw [e₁, e₂, ht] at s
        exact ⟨c, rfl, n', g.started s⟩
      · rw [ek]; exact List.mem_append_left _ (List.mem_singleton.2 (congrArg (fun h : Holding (types G) => Note.key (τ := types G) h.key) same).symm)
    refine J.next fresh core nx.lasts sub notes (fun _ m => .inl (e₀ ▸ m)) (fun j n' c d u _ => e₀ ▸ (J.first _ _ _ _ u).1) (fun _ _ _ => .inl)
      (fun c' j d' u => ?_) (fun _ _ _ _ => .inl) (fun a u => ?_) (fun x m => ?_) (fun τ m => ?_) fun _ _ _ _ _ => .inl
    · by_cases q : c = c'
      · subst q; cases at₀.symm.trans u; exact ⟨_, at₁, rfl, (rid_cons hI).trans hI.symm⟩
      · exact ⟨d', by rw [e₁, List.getElem?_set_ne q, u], rfl, rfl⟩
    · split_ifs at pb
      · obtain ⟨a', pa, -⟩ := pb
        obtain ⟨⟨t, s, v⟩, ek, -⟩ := new a' pa
        cases ek.symm.trans u
        exact ⟨pa ▸ List.mem_cons_self, t, g.started s, v⟩
      · rw [hk, pb, if_neg (lt_irrefl _)] at u; cases u
    · split_ifs at pb
      · obtain ⟨a', pa, -⟩ := pb
        rcases List.mem_cons.1 (pa ▸ m) with rfl | m
        exacts [(new a' pa).2.2, .inl m]
      · exact .inl (pb ▸ m)
    · refine (fresh_formed fr τ m).imp_right fun u S key K r' past e' ne => (ne ?_).elim
      subst u
      cases (List.cons.inj (congrArg Transcript.past e' :)).1; exact pl
end MoulinHelped.Threshold
