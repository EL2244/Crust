import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesOpenBase
/-! # The service over the KEM is the game with open keys -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.OnBytes (PairPoint RingCall)
open MoulinMajority.Linking.Name (rest)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
namespace Opening
variable {W : Gear G} {P : Finset (Party G × Party G)} {n : ℕ} {c : Ghost G} {r r' : Rung G} {g : Adaptive.OnBytes.Ring G} {s s' : Trunk G} {T : Tab (Lv G)} {T' : Tab (Below G)}

theorem Held.same (h : Held r s T T') (keys : r'.keys = r.keys) (coins : r'.coins = r.coins) (nos : ∀ x c n, (x, c, some n) ∈ r'.sends ↔ (x, c, some n) ∈ r.sends)
    (new : ∀ x, r'.sends.lookup x = none → r.sends.lookup x = none) (named : s'.named = s.named) (made : s'.ring.made = s.ring.made)
    (fallen : s.vault.fallen ⊆ s'.vault.fallen) : Held r' s' T T' := by
  refine ⟨fun z p => h.side z ?_, h.point, fun x a b => h.fresh x (fun u => a (fallen u)) (new x b), by rw [named, keys]; exact h.keys,
    fun x c n m => by rw [made]; exact h.drawn x c n ((nos ..).1 m), by rw [coins]; exact h.coins⟩
  rcases z with (_ | z) | _
  · trivial
  · rcases z with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    case base => cases z <;> exact p
    case coins => exact fun c n m => p c n ((nos ..).2 m)
    all_goals exact p
  · trivial
variable (W P n c r g s) in
/-- The states of the two games. -/
structure St : Prop where
  (vault : r.vault = s.vault) (ring : g = s.ring) (pk : r.pk = publicKeys W s.ring.seeds) (kept : r.kept = s.kept)
  sends : s.sends = r.sends.map fun z => (z.1, z.2.1)
  seeds : ∀ i ∈ s.vault.fallen, r.seeds.lookup i = some (s.ring.seeds i)
  names : ∀ x, (r.keys.lookup x).isSome → ∃ z ∈ s.named, (z.i, z.j, z.h) = x
  told : ∀ x c n, (x, c, some n) ∈ r.sends → x.1 ∈ s.vault.fallen → (r.coins.lookup x).isSome
  room : ∀ i j, s.ring.made.countP (fun y => y.sender = i ∧ y.host = j) + c.sends i j ≤ if (i, j) ∈ P then n else 0
abbrev none' : Svc G → Bool := fun _ => false
theorem St.next (h : St W P n c r g s) (x a) : St W P n (c.next none' x a) r g s :=
  { h with room := fun i j => (Nat.add_le_add_left (Nat.sub_le ..) _).trans (h.room i j) }
theorem lookup_map {A B C : Type} [BEq A] (f : B → C) (l : List (A × B)) (a : A) : (l.map fun z => (z.1, f z.2)).lookup a = (l.lookup a).map f := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨a', b⟩ := x; simp only [List.map_cons, List.lookup_cons]; split <;> simp [ih]
theorem not_mem_of_lookup {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a : A} (h : l.lookup a = none) (b) : (a, b) ∉ l := fun m => by
  have := List.lookup_eq_none_iff.1 h _ m; simp at this
theorem form_new (st : St W P n c r s.ring s) {i j h} (e : ¬ (r.keys.lookup (i, j, h)).isSome) (e' : ¬ ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, h)) :
    ∃ z : Named G, (z.i, z.j, z.h) = (i, j, h) ∧ (s.enter W i j (some h)).named = s.named ++ [z] ∧
      (Rung.form i r (j, some h)).serve (below (kit W P n)) s.ring = .ask (.inr z.mine) fun u => .ask (.inr z.theirs) fun v =>
        .ret ({ r with keys := r.keys ++ [((i, j, h), joined u v)] }, (s.enter W i j (some h)).ring) := by
  rw [Chest.enter, if_neg e']
  refine ⟨_, rfl, rfl, ?_⟩
  have same : (fun y : Adaptive.OnBytes.Capsule G => decide ((true : Bool) ∧ y.host = i ∧ y.ct = List.ofFn (h.from j i))) =
      fun y => decide (y.host = i ∧ y.ct = List.ofFn (h.from j i)) := funext fun y => decide_eq_decide.2 (and_iff_right rfl)
  have theirs (K : Stream → Rings G (Rung G)) : (Rung.ringed (.theirs i (List.ofFn (h.from j i)) (h.input j i)) >>= K).serve (below (kit W P n)) s.ring =
      .ask (.inr ((s.ring.made.findIdx? fun x => x.host = i ∧ x.ct = List.ofFn (h.from j i)).elim
        (s.ring.point true (List.ofFn (decaps W (s.ring.seeds i) (h.from j i))) (h.input j i)) (s.ring.under true · (h.input j i)))) fun v =>
        (K v).serve (below (kit W P n)) { s.ring with tried := s.ring.tried ++
          if (s.ring.made.findIdx? fun x => x.host = i ∧ x.ct = List.ofFn (h.from j i)).isSome then [] else [(i, List.ofFn (h.from j i))] } := by
    show Prog.bind (second (Adaptive.OnBytes.Ring.step ..)) _ = _
    rw [Adaptive.OnBytes.Ring.step, same]
    cases s.ring.made.findIdx? _
    · rfl
    · rw [Option.isSome_some, if_pos rfl, List.append_nil]; rfl
  rw [Rung.form, Option.elim_some, if_neg e, st.kept]
  dsimp only
  rcases (s.kept.lookup (i, j, h.from i j)).getD (.inr (List.ofFn (0 : Short))) with m | m
  all_goals exact congrArg (Prog.ask _) (funext fun u => theirs _)
/-- The step, where the rest of the run asks for the relation of states and tables alone. -/
theorem step (len : ∀ y m, (W.K.enc y m).1.length = 1568) (x : Svc G) (ok : Ghost.Ok none' c x) (inv : Inv c s) (st : St W P n c r g s) (held : Held r s T T')
    (K : (x.Ans × Rung G) × Adaptive.OnBytes.Ring G → Prog _ (Lv G) Bool) (K' : x.Ans × Trunk G → Low G Bool)
    (u : ∀ a r g s T T', St W P n (c.next none' x a) r g s → Held r s T T' → lazy (lawL G) (K ((a, r), g)) T true ≤ lazy (belowLaw G) (K' (a, s)) T' true) :
    lazy (lawL G) ((Rung.answer W x r).serve (below (kit W P n)) g >>= K) T true ≤ lazy (belowLaw G) ((code W x s).via ((plain false).run s []) >>= K') T' true := by
  obtain rfl := st.ring
  have still {β : Type} {r₀ s₀ g₀ T T'} (h : Held r₀ s₀ T T') {p : Rings G β} {q : Low G β} (sim : Sim r₀ s₀ (kit W P n) g₀ p q) (f : β → x.Ans × Rung G) (f' : β → Trunk G)
      (post : ∀ b, St W P n (c.next none' x (f b).1) (f b).2 g₀ (f' b) ∧ ∀ T T', Held r₀ s₀ T T' → Held (f b).2 (f' b) T T') :
      lazy (lawL G) ((f <$> p).serve (below (kit W P n)) g₀ >>= K) T true ≤ lazy (belowLaw G) (((fun b => ((f b).1, f' b)) <$> q) >>= K') T' true := by
    rw [MoulinMajority.Threshold.serve_map', bind_map_left, bind_map_left]
    exact sim _ _ (fun b T T' w => u _ _ _ _ T T' (post b).1 ((post b).2 T T' w)) T T' h
  have same (a : x.Ans) : St W P n (c.next none' x a) r s.ring s ∧ ∀ T T', Held r s T T' → Held r s T T' := ⟨st.next x a, fun _ _ => id⟩
  have now (a : x.Ans) := u a r _ s T T' (st.next x a) held
  cases x with
  | ora z | side z => exact still held (sim_ora z) (·, r) (fun _ => s) same
  | ask x => rw [code, Hop.via_map]; exact still held (sim_pub st.vault x) (·, r) (fun _ => s) same
  | more x =>
    rw [code, Hop.via_map]
    exact still held (sim_more st.vault rfl (st.vault ▸ inv.draws) st.told x) (·, r) (fun _ => s) same
  | pk j => rw [code, ← st.pk]; exact now _
  | fall j =>
    have store (r' : Rung G) (a : r'.vault.keys = s.vault.keys) (b : r'.seeds.lookup j = some (s.ring.seeds j)) (d : r'.pk = r.pk) : r'.store j = s.store W j := by
      simp only [Rung.store, Chest.store, OnBytes.Vault.ring, a, b, d, st.pk, Option.getD_some]
    rw [Rung.answer, code, st.vault]
    split_ifs with f
    · rw [← store r (by rw [st.vault]) (st.seeds j f) rfl]; exact now _
    let y : ℕ → Bytes := fun n => (s.ring.made[n]?.filter (·.sender = j)).elim [] (·.coins)
    let coins := r.sends.filterMap fun z => (z.2.2.filter fun _ => z.1.1 = j).map fun n => (z.1, fun k : Fin 32 => (y n).getD k 0)
    let v (l : List (Drawn G)) : Vault G := { s.vault with fallen := s.vault.fallen ++ [j], draws := s.vault.draws ++ l }
    let r' (l) : Rung G := { r with vault := v l, seeds := (j, s.ring.seeds j) :: r.seeds, coins := r.coins ++ coins }
    have sim : Sim r s (kit W P n) (dropped s j s.vault).ring
        ((s.vault.sources.filter (·.1 = j)).mapM fun x => do pure (⟨j, x.2, ← Rung.rd (.drawn j x.2), ← Rung.rd (.secret j x.2)⟩ : Drawn G))
        ((s.vault.sources.filter (·.1 = j)).mapM fun x => do pure (⟨j, x.2, ← look (.drawn j x.2), ← look (.secret j x.2)⟩ : Drawn G)) :=
      Sim.mapM _ fun x _ => (sim_rd _).bind fun _ => (sim_rd _).bind fun _ => .pure _
    refine le_of_eq_of_le ?_ ((still held sim (fun l => ((r' l).store j, r' l)) (fun l => dropped s j (v l)) fun l => ⟨?_, fun T T' w => ?_⟩).trans_eq ?_)
    · refine congrArg (fun p => lazy (lawL G) (p >>= K) T true) ?_
      show Prog.serve _ (Vault.fell s.vault Rung.rd j >>= _) (dropped s j s.vault).ring = _
      rw [Vault.fell, LawfulMonad.bind_assoc]; rfl
    · refine { st.next _ _ with vault := rfl, ring := rfl, seeds := fun i m => ?_, told := fun x a n m d => ?_ }
      · by_cases e : i = j
        · subst e; exact List.lookup_cons_self
        · exact (show List.lookup i ((j, s.ring.seeds j) :: r.seeds) = _ by rw [List.lookup_cons, beq_false_of_ne e]).trans
            (st.seeds i ((List.mem_append.1 m).resolve_right fun w => e (List.mem_singleton.1 w)))
      · show (List.lookup x (r.coins ++ coins)).isSome
        rw [List.lookup_append, Option.isSome_or, Bool.or_eq_true]
        refine (List.mem_append.1 d).imp (st.told x a n m) fun d => ?_
        cases e : coins.lookup x
        · exact absurd (List.mem_filterMap.2 ⟨_, m, by simp [List.mem_singleton.1 d]⟩) (not_mem_of_lookup e fun k : Fin 32 => (y n).getD k 0)
        · rfl
    · refine { w.same (r' := r) (s' := dropped s j (v l)) rfl rfl (fun _ _ _ => .rfl) (fun _ => id) rfl rfl (List.subset_append_left ..) with coins := fun p m => ?_ }
      refine (List.mem_append.1 m).elim (w.coins p) fun m => ?_
      obtain ⟨⟨x, a, o⟩, m₁, e⟩ := List.mem_filterMap.1 m
      obtain ⟨k, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨rfl, e'⟩ := Option.filter_eq_some_iff.1 e'
      obtain ⟨b, z, h₁, h₂, h₃, h₄⟩ := w.drawn x a k m₁
      refine h₄.trans (congrArg some (funext fun i => ?_))
      have : y k = List.ofFn b := by
        simp only [y, h₁, Option.filter_some, h₂, e', if_true, Option.elim_some, h₃]
      show b i = (y k).getD i 0
      rw [this, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
    · refine congrArg (fun p => lazy (belowLaw G) (p >>= K') T' true) ?_
      rw [Hop.via_map, Vault.fell, Hop.via_bind, MoulinMajority.Sealed.via_mapM, _root_.map_bind]
      exact congrArg _ (funext fun l => congrArg (fun a => Prog.ret (a, _)) (store (r' l) rfl List.lookup_cons_self rfl))
  | wish i x =>
    rw [Rung.answer, code, st.vault]
    split_ifs with f
    · exact now _
    have hi : i ∉ s.vault.fallen := fun m => f (.inl m)
    cases x with
    | old κ x =>
      have named (j) (m : j ∈ peers i x) (h) (e : κ j = some h) := inv.used _ (ok.1 j m h e) hi
      rw [Rung.wish, forms_none i _ fun y m h e => ?_, pure_bind, wishing, Hop.via_map]
      · refine still held (sim_answering st.vault i κ x fun j m z e => ?_) _
          (fun y => { s with vault := s.vault.noted i x, log := madeOf (.wish i (.old κ x)) y ++ s.log }) fun b => ⟨?_, fun T T' w => ?_⟩
        · cases o : κ j with
          | none => rw [o] at e; cases e
          | some h => rw [o, Chest.found, s.enter_known W (named j m h o)] at e; exact List.mem_of_find?_eq_some e
        · cases x <;> first | exact { st.next _ _ with } | exact { st.next _ _ with vault := congrArg (OnBytes.Vault.noted · i (.nonce _)) st.vault }
        · cases x <;> exact w.same rfl rfl (fun _ _ _ => .rfl) (fun _ => id) rfl rfl fun _ => id
      · obtain ⟨j, m', rfl⟩ := List.mem_map.1 m
        obtain ⟨z, a, b⟩ := named j m' h e
        obtain ⟨_, _, -, -, d⟩ := held.keys z a
        rw [← b, d]; rfl
    | cts x => exact still held (sim_rd (.base (.hash (.part x.bytes)))) (·, r) (fun _ => s) same
    | context parts ρ ρ' =>
      exact still held (.side (z := .inl (.inr (.base (.context parts ρ ρ')))) ⟨trivial, nofun⟩) (·, r) (fun y => { s with log := ⟨y, ρ, ρ'⟩ :: s.log })
        fun _ => ⟨{ st.next _ _ with }, fun _ _ w => { w with }⟩
    | wide w th =>
      exact still held ((sim_rd (.seeds i w th)).bind fun y => (Sim.side (z := .inl (.inr (.base (.source (y 0))))) ⟨trivial, nofun⟩).bind fun y =>
        .side (z := .inl (.inr (.base (.wide y)))) ⟨trivial, nofun⟩) (wideOf ·, r) (fun _ => s) fun _ => same _
    | send w t j =>
      rw [Rung.wish, wishing, Chest.send, st.sends, lookup_map]
      cases e : r.sends.lookup (i, w, t, j) with
      | some a => exact now _
      | none =>
      have off {a b} (x) (o : List.lookup x (((i, w, t, j), a, b) :: r.sends) = none) : x ≠ (i, w, t, j) ∧ r.sends.lookup x = none := by
        by_cases d : x = (i, w, t, j)
        · rw [d, List.lookup_cons_self] at o; cases o
        · exact ⟨d, by rwa [List.lookup_cons, beq_false_of_ne d] at o⟩
      simp only [Option.elim_none, Option.map_none, st.vault]
      split_ifs with d
      · rw [Functor.map_map, Hop.via_map, ← st.pk]
        refine still (r₀ := { r with sends := ((i, w, t, j), 0, none) :: r.sends }) (held.same rfl rfl (fun _ _ _ => by simp) (fun x o => (off x o).2) rfl rfl fun _ => id)
          (.side (z := coinsAt (i, w, t, j)) ⟨fun a n m => not_mem_of_lookup e (a, some n) (by simpa using m), fun ⟨_, _, _, _⟩ o => by cases o; simp⟩) _ _
          fun b => ⟨?_, fun T T' v => v.same rfl rfl (fun _ _ _ => by simp) (fun x o => ?_) rfl rfl fun _ => id⟩
        · exact { st.next _ _ with
            vault := rfl, pk := st.pk, kept := congrArg (· ++ _) st.kept, sends := rfl, told := fun x a n m => st.told x a n (by simpa using m) }
        · rw [List.lookup_cons, beq_false_of_ne (off x o).1]; exact (off x o).2
      have room := st.room i j
      have one : 1 ≤ c.sends i j := by simpa [sendTo] using ok.2.1 i j
      have may : s.ring.May (kit W P n) i j := by
        refine ⟨?_, rfl, inv.down ▸ hi, inv.down ▸ d, ?_⟩ <;> split_ifs at room with o
        exacts [o, by omega, by show _ < n; omega, by omega]
      have fresh := held.fresh (i, w, t, j) hi e
      show lazy _ (Prog.bind (Prog.bind (second (Adaptive.OnBytes.Ring.step ..)) _) _) _ _ ≤ _
      rw [Adaptive.OnBytes.Ring.step, if_pos may]
      refine (lazy_drawn (unif Short) _ T).trans_le (le_of_le_of_eq (avg_le_avg fun m _ => ?_)
        (lazy_new (ν := belowLaw G) (z := .inl (.inr (.coins i w t j))) _ fresh).symm)
      have ct := ofFn_asCt (len (W.K.gen (s.ring.seeds j)).1 m)
      refine u _ _ _ _ _ _ { st with
          vault := rfl, pk := st.pk, ring := ?_, kept := congrArg (· ++ _) st.kept, sends := rfl, told := fun x a n o h => ?_, room := fun a b => ?_ } ⟨fun z p => ?_, fun x => ?_, fun x a b => ?_,
        fun z o => ?_, fun x a n o => ?_, fun p o => ?_⟩
      · simp only [encaps, publicKeys, ct]; rfl
      · rcases List.mem_cons.1 o with o | o
        · cases o; exact absurd h hi
        · exact st.told x a n o h
      · have := st.room a b
        have := ok.2.1 a b
        simp only [List.countP_append, List.countP_singleton, Ghost.next, sendTo] at *
        by_cases o : i = a ∧ j = b <;> simp only [o, decide_true, decide_false, and_self, if_true, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, if_false] at * <;> omega
      · rw [put_ne _ _ fun (o : z = .inl (.inr (.coins i w t j))) => by subst o; exact p _ _ (.head _)]
        refine held.side z ?_
        rcases z with (_ | z) | _
        · trivial
        · rcases z with z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
          case base => cases z <;> exact p
          case coins => exact fun c n m => p c n (.tail _ m)
          all_goals exact p
        · trivial
      · exact (held.point x).trans (val_put (r := r) (z := coinsAt (i, w, t, j)) (fun a n => not_mem_of_lookup e (a, some n)) m x).symm
      · exact (put_ne (y := coinsAt x) _ _ fun o => (off x b).1 (by obtain ⟨_, _, _, _⟩ := x; cases o; rfl)).trans (held.fresh x a (off x b).2)
      · obtain ⟨a, b, h₁, h₂, h₃⟩ := held.keys z o
        exact ⟨a, b, val_ext (ext_update (z := coinsAt (i, w, t, j)) fresh m) h₁, val_ext (ext_update (z := coinsAt (i, w, t, j)) fresh m) h₂, h₃⟩
      · rcases List.mem_cons.1 o with o | o
        · cases o; exact ⟨m, _, List.getElem?_concat_length, rfl, rfl, put_self ..⟩
        · obtain ⟨b, y, h₁, h₂, h₃, h₄⟩ := held.drawn x a n o
          exact ⟨b, y, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₁).1).trans h₁, h₂, h₃, ext_update (z := coinsAt (i, w, t, j)) fresh m _ _ h₄⟩
      · exact ext_update (z := coinsAt (i, w, t, j)) fresh m _ _ (held.coins p o)
    | flow j h rid out R =>
      have tail (r₁ : Rung G) (st₁ : St W P n c r₁ (s.enter W i j h).ring (s.entered W i j h)) (v : r₁.vault = s.vault) (T T') (w : Held r₁ (s.entered W i j h) T T') :
          lazy (lawL G) ((r₁.under i j h R (.run rid (pairOf i j)) >>= fun y =>
            r₁.ask (.streams y (nums h R (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2)) >>= fun a =>
              r₁.padded i j h R rid (if out then (i, j) else (j, i)) >>= fun b => pure (update a .online b, r₁)).serve
            (below (kit W P n)) (s.enter W i j h).ring >>= K) T true ≤
          lazy (belowLaw G) ((wishing W i s (.flow j h rid out R)).via ((plain false).run s []) >>= K') T' true := by
        have found (z) (e : s.found W i j h = some z) : z ∈ (s.entered W i j h).named := by
          obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact List.mem_of_find?_eq_some e
        have pair : pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2 = pairOf i j := by cases out; exacts [Thin.pair_comm .., rfl]
        rw [under_eq rfl, padded_eq pair]
        refine le_of_eq_of_le ?_ ((still w ((sim_key v found (.keyed (.run rid (rising h R (pairOf i j))))).bind fun y =>
          (sim_pub v (.streams y (nums h R (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2))).bind fun a =>
            (sim_key v found (.pad rid (marks h R (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2))).map (update a .online))
          (·, r₁) (fun _ => s.entered W i j h) fun b => ⟨st₁.next _ _, fun _ _ => id⟩).trans_eq ?_)
        · simp only [_root_.map_bind, Functor.map_map]; rfl
        · simp only [wishing, Hop.via_bind, Hop.via_map, _root_.map_bind, Functor.map_map]
      rw [Rung.wish]
      rcases h with _ | h
      · exact tail r st st.vault T T' held
      by_cases e : (r.keys.lookup (i, j, h)).isSome
      · have e' := s.enter_known W (st.names _ e)
        have e'' := entered_known W s (st.names _ e)
        rw [Rung.form, Option.elim_some, if_pos e, pure_bind]
        have := tail r (by rw [e', e'']; exact st) st.vault T T' (e''.symm ▸ held)
        rwa [e'] at this
      have e' : ¬ ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, h) := fun ⟨z, a, b⟩ => by
        obtain ⟨_, _, -, -, d⟩ := held.keys z a
        rw [← b, d] at e; exact e rfl
      obtain ⟨z, z₁, z₂, z₃⟩ := form_new st e e'
      obtain ⟨l, l', z₄⟩ := entered_eq W s i j (some h)
      replace z₂ : (s.entered W i j (some h)).named = _ := z₂
      rw [MoulinMajority.Sessions.serve_bind', z₃, ← Common.extra (Chest.read peek z.mine)]
      refine read_both held z.mine fun a T T' w _ ha => ?_
      rw [← Common.extra (Chest.read peek z.theirs)]
      refine read_both w z.theirs fun b T T' w x hb => tail { r with keys := r.keys ++ [((i, j, h), joined a b)] } ?_ st.vault T T' ?_
      · refine { (show St W P n c r s.ring s from st) with
          vault := by rw [z₄]; exact st.vault, ring := rfl, pk := by rw [z₄]; exact st.pk, kept := by rw [z₄]; exact st.kept, sends := by rw [z₄]; exact st.sends
          seeds := by rw [z₄]; exact st.seeds, told := by rw [z₄]; exact st.told, room := by rw [z₄]; exact st.room, names := fun y m => ?_ }
        rw [z₂]
        rw [List.lookup_append, Option.isSome_or, Bool.or_eq_true] at m
        rcases m with m | m
        · exact (st.names y m).imp fun _ m => ⟨List.mem_append_left _ m.1, m.2⟩
        · refine ⟨z, by simp, z₁.trans ?_⟩
          by_contra d
          rw [List.lookup_cons, beq_false_of_ne (Ne.symm d)] at m; cases m
      · refine ⟨w.side, w.point, by rw [z₄]; exact w.fresh, fun y m => ?_, by rw [z₄]; exact w.drawn, w.coins⟩
        rw [z₂] at m
        rcases List.mem_append.1 m with m | m
        · obtain ⟨a, b, h₁, h₂, h₃⟩ := w.keys y m
          exact ⟨a, b, h₁, h₂, by rw [List.lookup_append, h₃]; rfl⟩
        · cases List.mem_singleton.1 m
          exact ⟨a, b, val_ext x ha, hb, by rw [List.lookup_append, z₁, Option.not_isSome_iff_eq_none.1 e, List.lookup_cons_self]; rfl⟩
theorem leaves_congr {Z : Type} {V : Z → Type} {L : α → Prop} {p : Prog Z V α} (h : Leaves L p) {K K' : α → Prog Z V β} (e : ∀ a, L a → K a = K' a) :
    p >>= K = p >>= K' := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem pre_plain (x : Svc G) (s : Trunk G) (a) : (plain false).pre x s a = pure a := by
  cases x <;> rfl
end Opening
open _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled.Opening in
theorem opened (k : Keeps) : Opened := fun G W P n m B len good => by
  have main := along (ν := lawL G) (ν' := belowLaw G) (h := Law.nest (Rung.answer W) (Opening.below (kit W P n))) (h' := (plain false).host W)
    (l := fun b t => b && decide (Calm t.2)) (l' := calm) (good_draw none') (good_ask none') (fun _ => (· ≤ ·)) (fun _ => mean_le')
    (fun c t T s T' => Inv c s.1 ∧ s.2 = [] ∧ Opening.St W P n c t.1 t.2 s.1 ∧ Opening.Held t.1 s.1 T T') (fun _ => False) (fun _ => False) nofun nofun nofun nofun
    (fun c a t T s T' h => by rw [calm, h.2.2.1.ring])
    (fun c x ⟨r, g⟩ T ⟨s, a⟩ T' K K' ok ⟨inv, e, st, held⟩ u _ _ => by
      obtain rfl : a = [] := e
      rw [Law.nest, Way.host, pre_plain, pure_bind, bind_map_left, bind_map_left,
        leaves_congr (leaves_via (k G W none' c s x ok inv).2.2.2.1 _) (K' := fun y => if Inv (c.next none' x y.1) y.2 then K' (y.1, y.2, []) else pure true)
          fun y w => (if_pos w.1).symm]
      refine Opening.step len x ok inv st held _ _ fun b r g s T T' st held => ?_
      split_ifs with i
      exacts [u b (r, g) T (s, []) T' ⟨i, rfl, st, held⟩, (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self true).symm]) (B ())
  rw [Adaptive.OnBytes.ring, comp_on, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), Way.worth, starts, MoulinMajority.Sessions.avg_swap]
  refine (lazy_drawn ..).trans_le (avg_le_avg fun x _ => (lazy_drawn ..).trans_le (avg_le_avg fun y _ => le_of_eq_of_le ?_
    (main _ ({ vault := { keys := y }, pk := publicKeys W x }, { seeds := x }) (fun _ => none) (first y x, []) (fun _ => none) good
      ⟨⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ => by simp [first], nofun, nofun⟩, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, nofun, nofun, nofun, fun i j => by simp [start, first]⟩,
        ⟨fun _ _ => rfl, fun ⟨x, _⟩ => by cases x <;> rfl, fun _ _ _ => rfl, nofun, nofun, nofun⟩⟩)))
  refine congrArg (fun p => lazy (lawL G) p (fun _ => none) true) (congrArg (Prog.bind _) (funext fun y => congrArg Prog.ret ?_))
  exact congrArg (y.1 && ·) (decide_eq_decide.2 .rfl)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
