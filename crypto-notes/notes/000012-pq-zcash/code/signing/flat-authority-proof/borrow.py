"""Loads another page's script as a module, without its printed output."""
import contextlib
import importlib.util
import io
import sys
from pathlib import Path

CODE = Path(__file__).resolve().parents[2]


def borrow(path):
    file = CODE / path
    sys.path.insert(0, str(file.parent))
    spec = importlib.util.spec_from_file_location(path.replace("/", "_").replace("-", "_")[:-3], file)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(module)
    sys.path.pop(0)
    return module
