#!/bin/bash
# edits.sh, in the folder src of Aeneas at the commit that tools.sh pins: our changes to the translator, by line numbers, each file from its end.
set -euo pipefail
files="PrePasses.ml interp/InterpExpressions.ml interp/InterpJoin.ml interp/InterpMatchCtxs.ml pure/PureMicroPasses.ml symbolic/SymbolicToPureTypes.ml"
sum() { [ "$(cat $files | sha256sum)" = "$1  -" ] || { echo "edits.sh: not the files $2"; exit 1; }; }
add() { sed -i "$2r /dev/stdin" $1; }   # FILE LINE: the text goes after that line
sum 5bbd4d79f27d788205542935a08032b4079d91d5d07f13a9701f09c1aeac22ee "of the pinned commit"

add PrePasses.ml 2343 <<'.'
  let crate = generalize_static (function_items_to_unit crate) in
.

add PrePasses.ml 2342 <<'.'
  let pat = NameMatcher.parse_pattern "core::ops::function::FnOnce" in
  TraitDeclId.Map.iter
    (fun id (d : trait_decl) ->
      if ExtractName.match_name crate pat d.item_meta.name then fn_once := Some id)
    crate.trait_decls;
.

add PrePasses.ml 2341 <<'.'
(** The type of a function item has one value and no data. Where the function is
    generic in a lifetime, we replace the type by [()]: Charon has already
    resolved the uses of the [Fn] traits to impls that call the function. *)
let function_items_to_unit (crate : crate) : crate =
  (object
     inherit [_] map_crate as super

     method! visit_TFnDef env b =
       if b.binder_regions = [] then super#visit_TFnDef env b else mk_unit_ty

     method! visit_constant_expr env c =
       match c.ty with
       | TFnDef { binder_regions = _ :: _; _ } -> mk_unit_const
       | _ -> super#visit_constant_expr env c
  end)
    #visit_crate
    () crate

(** Each type, function and impl of the crate whose interface has [&'static T],
    or an item so changed, gets a lifetime parameter in place of ['static]. *)
let generalize_static (crate : crate) : crate =
  let changed = Hashtbl.create 16 in
  let visitor =
    let extend id (_, r) (g : generic_args) =
      if Hashtbl.mem changed id then { g with regions = g.regions @ [ r ] }
      else g
    in
    object (self)
      inherit [_] map_crate as super

      method! visit_TRef env r ty kind =
        let r = if r = RStatic && kind = RShared then fst env else r in
        super#visit_TRef env r ty kind

      method! visit_item_meta _ m = m

      method! visit_type_decl_ref env x =
        let x = super#visit_type_decl_ref env x in
        { x with generics = extend (IdType x.id) env x.generics }

      method! visit_fun_decl_ref env x =
        let x = super#visit_fun_decl_ref env x in
        { x with generics = extend (IdFun x.id) env x.generics }

      method! visit_trait_impl_ref env x =
        let x = super#visit_trait_impl_ref env x in
        { x with generics = extend (IdTraitImpl x.id) env x.generics }

      method! visit_fn_ptr env x =
        let x = super#visit_fn_ptr env x in
        match x.kind with
        | Fun id -> { x with generics = extend (IdFun id) env x.generics }
        | _ -> x

      method! visit_locals _ = super#visit_locals (RStatic, RErased)
      method! visit_block _ = super#visit_block (RStatic, RErased)

      method item : 'a. item_id -> generic_params -> (region * region -> generic_params -> 'a) -> 'a =
        fun id g visit ->
          if not (Hashtbl.mem changed id) then visit (RStatic, RStatic) g
          else
            let index = RegionId.of_int (List.length g.regions) in
            let r = RVar (Free index) in
            let param =
              { index; name = Some "'s"; variance = VaUnknown; mutability = LtShared }
            in
            visit (r, r) { g with regions = g.regions @ [ param ] }

      method! visit_type_decl _ d =
        self#item (IdType d.def_id) d.generics (fun env generics ->
            super#visit_type_decl env { d with generics })

      method! visit_fun_decl _ d =
        self#item (IdFun d.def_id) d.generics (fun env generics ->
            super#visit_fun_decl env { d with generics })

      method! visit_trait_impl _ d =
        self#item (IdTraitImpl d.def_id) d.generics (fun env generics ->
            super#visit_trait_impl env { d with generics })

      method probe_type = super#visit_type_decl (RErased, RErased)
      method probe_fun = super#visit_fun_decl (RErased, RErased)
      method probe_impl = super#visit_trait_impl (RErased, RErased)
    end
  in
  let rec grow () =
    let size = Hashtbl.length changed in
    let mark id (meta : item_meta) differs =
      if meta.is_local && differs then Hashtbl.replace changed id ()
    in
    TypeDeclId.Map.iter
      (fun id (d : type_decl) ->
        mark (IdType id) d.item_meta ((visitor#probe_type d).kind <> d.kind))
      crate.type_decls;
    FunDeclId.Map.iter
      (fun id (d : fun_decl) ->
        let d = { d with body = OpaqueBody } in
        match d.src with
        | GlobalInitializerFun _ -> ()
        | _ -> mark (IdFun id) d.item_meta (visitor#probe_fun d <> d))
      crate.fun_decls;
    TraitImplId.Map.iter
      (fun id (d : trait_impl) ->
        mark (IdTraitImpl id) d.item_meta (visitor#probe_impl d <> d))
      crate.trait_impls;
    if Hashtbl.length changed > size then grow ()
  in
  grow ();
  visitor#visit_crate (RStatic, RStatic) crate

let fn_once : TraitDeclId.id option ref = ref None

.

add PrePasses.ml 119 <<'.'
        else if never_returns st then [ { st with kind = Abort (Panic None) } ]
.

add PrePasses.ml 114 <<'.'
  (* A call whose result has type [!] does not return: we count it as a panic. *)
  let never_returns (st : statement) : bool =
    match st.kind with
    | Call ({ dest = { ty = TNever; _ }; func = FnOpRegular { kind = Fun id; _ }; _ }, _) ->
        (FunDeclId.Map.find id crate.fun_decls).item_meta.is_local
    | _ -> false
  in
.

add interp/InterpExpressions.ml 539 <<'.'
      | CAdt (None, []) when ty_is_unit cv.ty ->
          (mk_unit_value, ctx, fun e -> e)
.

add interp/InterpJoin.ml 1391 <<'.'
  (* The abstractions that are now the same on both sides stay as they are. *)
  let fixed_aids =
    AbsId.Set.union fixed_aids
      (AbsId.Set.diff
         (compute_fixed_abs_ids src_ctx tgt_ctx)
         (AbsId.Set.of_list input_abs))
  in

.

add interp/InterpMatchCtxs.ml 2354 <<'.'
    let held = List.filter (fun (v : tavalue) -> not (is_aignored v.value)) in
    let avalues0, avalues1 = (held avalues0, held avalues1) in
.

add interp/InterpMatchCtxs.ml 562 <<'.'
        (* Loans that ended before the branches. *)
        | AEndedMutLoan l0, AEndedMutLoan l1 when compare_aended_mut_loan l0 l1 = 0 -> v0
        | AEndedSharedLoan (sv0, av0), AEndedSharedLoan (sv1, av1) ->
            { value = ALoan (AEndedSharedLoan (match_rec sv0 sv1, match_arec av0 av1)); ty }
.

add interp/InterpMatchCtxs.ml 420 <<'.'
        (* End the shared loan and try again. *)
        | VSharedLoan (id0, _), VMutLoan _ ->
            raise (ValueMatchFailure (LoanInLeft id0))
        | VMutLoan _, VSharedLoan (id1, _) ->
            raise (ValueMatchFailure (LoanInRight id1))
.
sed -i 418,420d interp/InterpMatchCtxs.ml

# KEEP_CALLS turns off the merging of equal calls.
sed -i '57s/None/Some (fun _ -> Sys.getenv_opt "KEEP_CALLS" = None)/' pure/PureMicroPasses.ml

add symbolic/SymbolicToPureTypes.ml 84 <<'.'
  (* [call_once] also returns what its [&mut] arguments give back. *)
  let decl_generics =
    match (tr.generics.types, decl_generics.types) with
    | [ _; TAdt { builtin = Some TTuple; generics; _ }; _ ], [ self; args; out ]
      when !PrePasses.fn_once = Some tr.id ->
        let back = function
          | T.TRef (_, _, RMut) as ty -> Some (translate_ty ty)
          | _ -> None
        in
        let back = List.filter_map back generics.types in
        let out = if back <> [] && out = mk_unit_ty then back else out :: back in
        { decl_generics with types = [ self; args; mk_simpl_tuple_ty out ] }
    | _ -> decl_generics
  in
.

sum 1d80809c7c451a27c7c38001e3a4557d5c8e75870b28b03e69b9a92d3b1e5df0 "expected after the changes"
